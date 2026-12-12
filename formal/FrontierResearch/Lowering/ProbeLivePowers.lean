import FrontierResearch.Lowering.ProbeLiveTemplate
import FrontierResearch.Lowering.ProbeLiveTwice
import FrontierResearch.Problem5.F1.Q010

/-! Test the actual unary observations of Q004. At the identity and
a closed G, one order-two declaration answers every Q010.liftAt G n.
Two first-order binders suffice uniformly. At one first-order binder,
the two outputs must already agree up to conversion. -/
namespace FrontierResearch.Lowering.ProbeLivePowers

open Problem5 Problem5.Omega ArrowPrefixes ProbeLiveTwice
open F1.Q010 (iterTy liftAt)
open Rigid (unary high)
open UniformArrowOperand

def identity := Ty.abs .star (.var 0)
def double := Ty.abs .star (.arr (.var 0) (.var 0))

/-- H is observed only at I and G. -/
def packed (g : Ty) := Ty.all high (.arr (.app (.var 0) identity) (.app (.var 0) g))

private def power (n : Nat) := Ty.abs unary (iterTy (.var 0) (.var 1) n)

private theorem kind_iter (kg : F1.HasKind d g unary) (kx : F1.HasKind d x .star) (n : Nat) :
    F1.HasKind d (iterTy g x n) .star := by
  induction n with
  | zero => exact kx
  | succ n ih => exact .app kg ih

private theorem shift (kg : F1.HasKind [] g unary) : g.rename Nat.succ = g := by
  rw [← ConversionNormal.substVarRename,Shared.closed_sub kg]

theorem kind_lift (kg : F1.HasKind [] g unary) (n : Nat) :
    F1.HasKind d (liftAt g n) .star := by
  rw [liftAt,shift kg]
  exact .all (.arr (.var rfl) (kind_iter (Shared.closed_kind kg) (.var rfl) n))

private theorem kp (kg : F1.HasKind [] g unary) : HasKind d (packed g) .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl)))
    (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kg))))

private theorem choose (n : Nat) : HasKind [.star] (power n) high :=
  .abs (F1.Embedding.hasKind_embed (kind_iter (.var rfl) (.var rfl) n))

private theorem run (g : Ty) (n : Nat) :
    Conv (.app (power n) g) (iterTy g (.var 0) n) := by
  have eq : instantiate (iterTy (.var 0) (.var 1) n) g = iterTy g (.var 0) n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (Ty.app g) ih
  rw [← eq]
  exact .beta

private theorem same (n : Nat) : Conv (iterTy identity (.var 0) n) (.var 0) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Conv.beta).trans ih

/-- All n use the very same declaration of the variable. -/
theorem higher (kg : F1.HasKind [] g unary) (n : Nat) :
    HasType [] [packed g] (.var 0) (liftAt g n) := by
  have p := kp (d := []) kg
  have sh : (packed g).rename Nat.succ = packed g := by
    rw [← ConversionNormal.substVarRename,Shared.closed_omega_sub p]
  have raw := HasType.inst (HasType.var (g := [packed g]) (i := 0) rfl (kp kg)) (choose n)
  let s := FiniteClients.oneSub (power n)
  change HasType [.star] [packed g] (.var 0)
    (.arr (.app (power n) identity) (.app (power n) (g.subst s))) at raw
  rw [Shared.closed_sub kg] at raw
  rw [liftAt,shift kg]
  apply HasType.gen
  rw [List.map_cons,List.map_nil,sh]
  exact .conv raw (.arr ((run identity n).trans (same n)) (run g n))
    (.arr (.var rfl) (F1.Embedding.hasKind_embed (kind_iter (Shared.closed_kind kg) (.var rfl) n)))

/-- A single declaration at two first-order binders works for every
G and n, even when different clients choose different constructors. -/
theorem lower (kg : F1.HasKind [] g unary) (n : Nat) :
    F1.HasType [] [scheme] (.var 0) (liftAt g n) := by
  rw [liftAt,shift kg]
  apply F1.HasType.gen
  have ks : F1.HasKind [.star] scheme .star := .all (.all (.arr (.var rfl) (.var rfl)))
  exact specialize (.var rfl ks) (.var rfl) (kind_iter (Shared.closed_kind kg) (.var rfl) n)

def One (k : Kind) (a b : Ty) := ∃ p, HasKind [] p .star ∧ Has [k] p ∧
  HasType [] [p] (.var 0) a ∧ HasType [] [p] (.var 0) b

theorem one_iff (hk : F1.FirstKind k) (kg : F1.HasKind [] g unary)
    (kj : F1.HasKind [] j unary) (m n : Nat) :
    One k (liftAt g m) (liftAt j n) ↔
      Conv (iterTy g (.var 0) m) (iterTy j (.var 0) n) := by
  rw [liftAt,liftAt,shift kg,shift kj]
  let a := iterTy g (.var 0) m
  let b := iterTy j (.var 0) n
  have ka : F1.HasKind [.star] a .star := kind_iter (Shared.closed_kind kg) (.var rfl) m
  have kb : F1.HasKind [.star] b .star := kind_iter (Shared.closed_kind kj) (.var rfl) n
  constructor
  · rintro ⟨p,kp',hp,l,r⟩
    exact ProbeLiveHead.unique (d := [.star]) (i := 0) (x := a) (y := b) hk kp' hp rfl
      (.all (.arr (.var rfl) ka)) (.all (.arr (.var rfl) kb)) l r
  · intro eq
    let row : ProbeLiveTemplate.Request :=
      ⟨[.star],0,a,⟨inferInstance,trivial⟩,rfl,ka⟩
    obtain ⟨p,kp',hp,use⟩ := ProbeLiveTemplate.supply hk ka
    have self : ProbeLiveTemplate.Answers a row := by
      have hit := Shared.scoped_sub (F1.Embedding.hasKind_embed ka)
        (r := FiniteClients.oneSub (.var 0)) (s := Ty.var) (by
          intro i k pos
          cases i with
          | zero => rfl
          | succ i => simp at pos)
      rw [ConversionCore.tyIdentity] at hit
      change Conv (a.subst (FiniteClients.oneSub (.var 0))) a
      rw [hit]
      exact .refl
    have l := F1.Embedding.hasType_embed (use row self)
    exact ⟨p,F1.Embedding.hasKind_embed kp',hp,l,
      .conv l (.all (.arr .refl eq)) (.all (.arr (.var rfl) (F1.Embedding.hasKind_embed kb)))⟩

/-- The result constrains the local receiver. Both copies of the prefix
are required, but the inner declaration may use the outer variable. -/
def AtWidth (k : Kind) (a b : Ty) :=
  ∃ p, Has [k] p ∧ HasType [] [] twice (.all k (.arr p (result a b)))

theorem width_iff (ka : F1.HasKind [] a .star) (kb : F1.HasKind [] b .star) :
    AtWidth k a b ↔ One k a b := by
  constructor
  · rintro ⟨p,hp,h⟩
    have kr : F1.HasKind [] (result a b) .star := by
      have u : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
      exact .arr (.arr ka (.arr kb u)) u
    have op := HasType.inst h (SpliceOmega.filler_kind [] k)
    let s := FiniteClients.oneSub (SpliceOmega.filler k)
    change HasType [] [] twice (.arr (p.subst s) ((result a b).subst s)) at op
    rw [Shared.closed_sub kr] at op
    exact ⟨_,LocalTrace.left (LocalKinding.proper op),hp.sub s,requests op⟩
  · rintro ⟨p,hp,shape,l,r⟩
    have kh : HasKind [] (receiver a b) .star := HasKind.arr (LocalKinding.proper l) (.arr (LocalKinding.proper r)
      (HasKind.all (k := .star) (.arr (.var rfl) (.var rfl))))
    have slot {t : Ty} := (SharedLookup.slot_iff (t := t) hp (i := 1) (g := [receiver a b,p]) rfl)
    have src : HasType [] [] twice (.arr p (result a b)) :=
      .lam hp (.lam kh (.app (.app (.var rfl kh) (slot.mpr l)) (slot.mpr r)))
    have openBody := PointwiseSource.substitute_types (e := [k]) (s := Ty.var) src (by intro i j pos; simp at pos)
    refine ⟨p,shape,.gen ?_⟩
    simpa only [ConversionCore.tyIdentity,List.map_nil] using openBody

/-- One fixed packed declaration realizes all pairs on the unchanged
closed lambda. The choices of m and n are independent. -/
theorem higher_pair (kg : F1.HasKind [] g unary) (m n : Nat) :
    AtWidth high (liftAt g m) (liftAt g n) :=
  (width_iff (kind_lift kg m) (kind_lift kg n)).mpr
    ⟨packed g,kp kg,⟨_,_,.refl⟩,higher kg m,higher kg n⟩

theorem first_pair (kg : F1.HasKind [] g unary) (m n : Nat) :
    F1.HasType [] [] twice (.all .star (.all .star
      (.arr scheme (result (liftAt g m) (liftAt g n))))) := by
  have src := realize (p := scheme) (.all (.all (.arr (.var rfl) (.var rfl))))
    (lower kg m) (lower kg n)
  have add := VacuousPrefix.add [.star,.star] ⟨inferInstance,inferInstance,trivial⟩ src
  rw [VacuousPrefix.wrap,BinderMaps.shift_eq,← ConversionNormal.substVarRename,
    Shared.closed_sub (F1.Boundary.typing_is_proper src)] at add
  exact add

/-- A step appending an arrow on the right strictly separates the
iteration counts. Its domain can depend on its argument. -/
theorem counts (hk : F1.FirstKind k) (kg : F1.HasKind [] g unary)
    (step : ∀ x, ∃ a, Conv (.app g x) (.arr a x)) (m n : Nat) :
    AtWidth k (liftAt g m) (liftAt g n) ↔ m = n := by
  rw [width_iff (kind_lift kg m) (kind_lift kg n),one_iff hk kg kg]
  constructor
  · intro eq
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        obtain ⟨_,r⟩ := step (iterTy g (.var 0) n)
        exact (CallDichotomy.no_rigid (.var (i := 0))
          (.arrow trivial (eq.trans r).sym)).elim
    | succ m ih =>
      obtain ⟨_,l⟩ := step (iterTy g (.var 0) m)
      cases n with
      | zero =>
        exact (CallDichotomy.no_rigid (.var (i := 0))
          (.arrow trivial (eq.sym.trans l).sym)).elim
      | succ n =>
        obtain ⟨_,r⟩ := step (iterTy g (.var 0) n)
        exact congrArg Nat.succ (ih n (RigidAtoms.conv_arr_parts (l.sym.trans (eq.trans r))).2)
  · rintro rfl
    exact .refl

theorem double_iff (hk : F1.FirstKind k) (m n : Nat) :
    AtWidth k (liftAt double m) (liftAt double n) ↔ m = n :=
  counts hk (.abs (.arr (.var rfl) (.var rfl))) (fun x => ⟨x,.beta⟩) m n

theorem prepend_iff (hk : F1.FirstKind k) (m n : Nat) :
    AtWidth k (liftAt F1.Q010.prepend m) (liftAt F1.Q010.prepend n) ↔ m = n :=
  counts hk (.abs (.arr (.all (.arr (.var rfl) (.var rfl))) (.var rfl)))
    (fun _ => ⟨F1.Q010.domain,.beta⟩) m n

/-- With the constant unary constructor the first two requests are
exactly the identity and constant-result example, up to conversion. -/
theorem constant_pair (hc : F1.HasKind [] c .star) :
    AtWidth high U (returns c) := by
  let g := Ty.abs .star c
  have kg : F1.HasKind [] g unary := .abs (Shared.closed_kind hc)
  have u : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have v : F1.HasKind [] (returns c) .star := .all (.arr (.var rfl) (Shared.closed_kind hc))
  have resp := higher kg 1
  rw [liftAt,shift kg] at resp
  have beta : Conv (.app g (.var 0)) c := by
    have step : Conv (.app g (.var 0)) (c.subst (FiniteClients.oneSub (.var 0))) := .beta
    rwa [Shared.closed_sub hc] at step
  exact (width_iff u v).mpr ⟨_,kp kg,⟨_,_,.refl⟩,higher kg 0,
    .conv resp (.all (.arr .refl beta)) (F1.Embedding.hasKind_embed v)⟩

end FrontierResearch.Lowering.ProbeLivePowers
