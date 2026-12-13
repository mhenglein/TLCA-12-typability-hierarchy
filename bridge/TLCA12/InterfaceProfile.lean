import TLCA12.InterfaceTerm

/-!
An arrow shape ignores neutral heads and unused quantifiers. The same
shape predicate can therefore be imposed on both sides of translation.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

inductive Shape where
  | leaf
  | arrow (s t : Shape)

inductive Shows : Tree → Shape → Prop where
  | base : Shows .base .leaf
  | arr : Shows a s → Shows b t → Shows (.arr a b) (.arrow s t)
  | blk : Shows a s → Shows (.blk a) s

/-- Constructor conversion is allowed. A leaf has neutral normal head.
The binder of a vacuous quantifier cannot occur in its body. -/
inductive Matches {K : List Kind} : Con K .star → Shape → Prop where
  | atom {a} : exposed (Spine.nf a) = false → decorate (Spine.nf a) = .blk .base →
      Matches a .leaf
  | arr : Matches a s → Matches b t → Matches (.arr a b) (.arrow s t)
  | vac (j : Kind) : Matches a s → Matches (.all j (a.ren KRen.wk)) s
  | conv : Con.Conv a b → Matches b s → Matches a s

variable {K : List Kind} {a : Con K .star} {s : Shape} {Y : Tree}

/-- The first component of an unpacked challenge is valid, even for the
default pair returned outside the image of the packing operation. -/
private theorem challenge (j : Kind) (f : Dim → Val Form j → Form) (u : Dim) (n : Point) :
    (model.space j).ok Dim.id (((Form.allN (model.space j) f).unpack u n).1) := by
  apply (model.ok_at j u _).mp
  unfold Fam.unpack
  split
  next h =>
    obtain ⟨⟨c,hc⟩,_⟩ := h.choose_spec
    exact ⟨_,hc.1⟩
  next => exact (model.valid j).tr.pt_ok u

private theorem vacuous (j : Kind)
    (h : ∀ u x n, (model.den a (model.baseEnv K)).observe u x n = Y)
    (u : Dim) (x n : Point) :
    (model.den (.all j (a.ren KRen.wk)) (model.baseEnv K)).observe u x n = .blk Y := by
  rw [Frame.den_all, Form.observe]
  simp only [Form.all,Form.allRead]
  rw [Frame.body_app _ _ _ _ (challenge _ _ _ _),Frame.den_wk]
  have natural (v) : model.den a (model.actEnv (model.baseEnv K) v) =
      (model.den a (model.baseEnv K)).pull v := by
    unfold Frame.den
    rw [← model.eval_nat a (model.baseOk K)]
    exact IsBase.act (D := model) _ _
  rw [natural,Form.pull_observe,h]

theorem Matches.observe (h : Matches a s) :
    ∃ T, Shows T s ∧ ∀ u x n, (model.den a (model.baseEnv K)).observe u x n = T := by
  induction h with
  | atom clearType eq => exact ⟨_,.blk .base,fun u x n => (shape clearType u x n).trans eq⟩
  | arr _ _ ih jh =>
    obtain ⟨X,sx,hx⟩ := ih
    obtain ⟨Y,sy,hy⟩ := jh
    refine ⟨_,.blk (.arr sx sy),?_⟩
    intro u x n
    rw [Frame.den_arr,Form.observe]
    simp only [Form.arr,Form.arrRead,hx,hy]
  | vac j _ ih =>
    obtain ⟨T,ht,e⟩ := ih
    exact ⟨_,.blk ht,vacuous j e⟩
  | conv eq _ ih => rwa [model.den_conv eq (model.baseOk K)]

theorem Matches.rigid (h : Matches a s) : Rigid (model.den a (model.baseEnv K)) := by
  obtain ⟨T,_,e⟩ := h.observe
  exact fun _ _ _ _ => (e _ _ _).trans (e _ _ _).symm

theorem Shows.act (h : Shows Y s) (u : Dim) : Y.act u = Y := by
  induction h generalizing u with
  | base => rfl
  | arr _ _ ih jh => rw [Tree.act,ih,jh]
  | blk _ ih => rw [Tree.act,ih]

/-- Write every block as exactly k unused binary quantifiers. -/
def block (n : Nat) (a : Con K .star) : Con K .star :=
  match n with
  | 0 => a
  | k+1 => .all (Target.arity 2) ((block k a).ren KRen.wk)

theorem block_ren {L : List Kind} (r : KRen K L) (n : Nat) :
    (block n a).ren r = block n (a.ren r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block,Con.ren,block,← ih,Con.ren_ren,Con.ren_ren]
    rfl

theorem Matches.block (h : Matches a s) (k : Nat) : Matches (Interface.block k a) s := by
  induction k with
  | zero => exact h
  | succ k ih => exact .vac _ ih

theorem variableMatches (x : KVar K .star) : Matches (.var x) .leaf := by
  have h : Spine.nf (.var x) = .var x := Spine.nf_of_safe trivial
  exact .atom (by simp [h,exposed]) (by simp [h,decorate])

/-- This reading is used only for trees satisfying Shows, so the selector
case is unreachable. -/
def simple (k : Nat) (x : KVar K .star) : Tree → Con K .star
  | .arr a b => .arr (simple k x a) (simple k x b)
  | .blk a => block k (simple k x a)
  | _ => .var x

theorem simple_ren {L : List Kind} (r : KRen K L) (k : Nat) (x : KVar K .star) (T : Tree) :
    (simple k x T).ren r = simple k (r x) T := by
  induction T with
  | base | sel => rfl
  | arr a b ih jh => rw [simple,Con.ren,ih,jh]; rfl
  | blk a ih => rw [simple,block_ren,ih]; rfl

theorem Shows.simple (h : Shows Y s) (k : Nat) (x : KVar K .star) :
    Matches (Interface.simple k x Y) s := by
  induction h with
  | base => exact variableMatches x
  | arr _ _ ih jh => exact .arr ih jh
  | blk _ ih => exact ih.block k

open Target in
theorem Shows.read {W : World} (h : Shows Y s) (k : Nat) (e : Target.Env W)
    (p : Names W K) :
    Target.read p (eval k Y e) = Interface.simple k (p e.base) Y := by
  induction h generalizing W K with
  | base => rfl
  | arr _ _ ih jh => rw [eval,Target.read,ih,jh]; rfl
  | @blk T s _ ih =>
    have more {W : World} {L : List Kind} (q : Names W L) (f : Target.Env W) (n : Nat) :
        Target.read q (bindBlock (eval k T) n f) =
        block n (Interface.simple k (q f.base) T) := by
      induction n generalizing W L with
      | zero => exact ih _ _
      | succ n jh =>
        rw [bindBlock, Target.read, jh, block, block_ren]
        exact congrArg (fun a => Con.all (arity 2) (block n a))
          (simple_ren (KRen.wk (j := arity 2)) k (q f.base) T).symm
    exact more p e.start k

theorem Shows.matches (h : Shows Y s) (k : Nat) :
    Matches (Target.read Target.singletonNames (Target.eval k Y Target.initial)) s := by
  rw [h.read]
  exact h.simple _ _

/-- A fixed shape on the two sides of an endomorphism survives even for
a term which is not syntactically an abstraction. Equality is literal. -/
theorem sameEnd {m : Tm} (src : Omega [] m (.arr a a)) (h : Matches a s) :
    ∃ B : Con [.star] .star, Matches B s ∧ Ranked 1 [] m (.arr B B) := by
  obtain ⟨T,ht,e⟩ := h.observe
  obtain ⟨_,win⟩ := src.interpret
  have ok := model.baseOk K
  obtain ⟨_,real⟩ := model.den_ok (.arr a a) ok
  have hp : Gam.pOk (model.ctx [] (model.baseEnv K)) [] := Gam.pOk_nil.mpr rfl
  have source := win.sound ok hp (real.neg.tr.pt_ok _)
  have result : Good [] m (.arr T T) := by
    apply Good.vac
    rw [Frame.den_arr,Form.observe] at source
    simp only [Form.arr,Form.arrRead,e,Frame.ctx_nil,Gam.view] at source
    simpa only [Tree.act,ht.act] using source
  obtain ⟨k,hk⟩ := result
  exact ⟨_,ht.matches k,(hk k (Nat.le_refl _) Target.initial).has.toRanked Target.singletonNames⟩

theorem noShape {r : Nat} (hr : 1 ≤ r) (src : Omega [] (Tm.witness r) (.arr a a)) :
    ¬ ∃ s, Matches a s := by
  rintro ⟨s,h⟩
  obtain ⟨B,_,hb⟩ := sameEnd src h
  exact Nat.not_lt_of_ge hr ((witness_exact_order r 1).mp ⟨_,B,hb⟩)

end TLCA12.Interface
