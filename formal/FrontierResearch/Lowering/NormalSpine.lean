import FrontierResearch.Lowering.NormalInversion
import FrontierResearch.Lowering.StateTransition

/-! A variable-headed spine in a simple context has a simple result.
Implicit universals can add only vacuous quantifiers to that result. -/
namespace FrontierResearch.Lowering.NormalSpine

open Problem5 Problem5.Omega ObserverPairs ConversionCore NormalInversion
open FiniteClients (oneSub)

inductive Neutral : Term → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f u)

/-- s can be surrounded by vacuous universals and β-conversions. -/
inductive Covered : Ty → Ty → Prop where
  | same : Conv s t → Covered s t
  | all {s b : Ty} {k : Kind} {t : Ty} : Covered (s.rename Nat.succ) b → Conv (.all k b) t → Covered s t

theorem Covered.conv (h : Covered s t) (cv : Conv t u) : Covered s u := by
  cases h with
  | same e => exact .same (e.trans cv)
  | all inner e => exact .all inner (e.trans cv)

private theorem Covered.sub (h : Covered a b) (s : Nat → Ty) : Covered (a.subst s) (b.subst s) := by
  induction h generalizing s with
  | same cv => exact .same (Rigid.raw_sub cv s)
  | @all a t k b inner cv ih =>
    apply Covered.all (b := t.subst (liftSub s)) (k := k) _ (Rigid.raw_sub cv s)
    have eq : (a.rename Nat.succ).subst (liftSub s) = (a.subst s).rename Nat.succ := by
      rw [tySR, tyRS]; rfl
    exact eq ▸ ih (liftSub s)

private theorem Covered.inst (os : Ordinary s) (h : Covered s (.all k b)) (a : Ty) :
    Covered s (instantiate b a) := by
  cases h with
  | same cv => exact (all_disjoint os cv.sym).elim
  | all inner cv =>
    obtain ⟨rfl, bodies⟩ := all_parts cv
    have hs := inner.sub (oneSub a)
    rw [StateTransition.drop_rename] at hs
    exact hs.conv (LocalKinding.inst_congr bodies .refl)

theorem Covered.exact_type (h : Covered s t) (os : Ordinary s) (ot : Ordinary t) : s = t := by
  cases h with
  | same cv => exact same_normal (normal os) (normal ot) cv
  | all _ cv => exact (all_disjoint ot cv).elim

private theorem Covered.arrow (h : Covered s (.arr x y)) (os : Ordinary s) :
    ∃ a b, s = .arr a b ∧ Conv x a ∧ Conv b y := by
  cases h with
  | same cv =>
    obtain ⟨a,b,eq,_,_,l,r⟩ := arrow_parts os cv.sym
    exact ⟨a,b,eq,l,r.sym⟩
  | all _ cv => exact (arrow_not_all cv.sym).elim

/-- A variable-headed application chain, with no condition on its arguments. -/
inductive Headed (i : Nat) : Term → Prop where
  | var : Headed i (.var i)
  | app : Headed i f → Headed i (.app f u)

/-- If the declaration of the head is an atom, it cannot take an argument.
Other declarations, implicit instantiations and argument terms are unrestricted. -/
theorem atomic_head (ht : HasType d g m t) (head : Headed i m)
    (look : g[i]? = some a) (atom : Conv a (.var j)) :
    m = .var i ∧ Covered (.var j) t := by
  induction ht generalizing i a j with
  | var actual _ =>
    cases head
    have eq := Option.some.inj (actual.symm.trans look)
    subst_vars
    exact ⟨rfl, .same atom.sym⟩
  | lam => cases head
  | app _ _ ih _ =>
    cases head with
    | app prev =>
      obtain ⟨_, relation⟩ := ih prev look atom
      obtain ⟨_, _, bad, _, _⟩ := relation.arrow Ordinary.var
      cases bad
  | @gen k d g m b _ ih =>
    have moved := Finite.map_getElem? (Ty.rename Nat.succ) look
    obtain ⟨eq, relation⟩ := ih head moved (ConversionNormal.convRename atom Nat.succ)
    exact ⟨eq, .all relation .refl⟩
  | inst _ _ ih =>
    obtain ⟨eq, relation⟩ := ih head look atom
    exact ⟨eq, relation.inst Ordinary.var _⟩
  | conv _ cv _ ih =>
    obtain ⟨eq, relation⟩ := ih head look atom
    exact ⟨eq, relation.conv cv⟩

/-- The original source declarations g may differ from the ordinary
declarations Γ by conversion. Each argument has an actual Fω judgment at
the domain found on the ordinary head declaration. -/
inductive Spine (d : List Kind) (g Γ : List Ty) : Term → Ty → Prop where
  | var : Γ[i]? = some t → Spine d g Γ (.var i) t
  | app : Spine d g Γ f (.arr a b) → HasType d g u a → Spine d g Γ (.app f u) b

abbrev OrdinaryCtx (Γ : List Ty) := ∀ t ∈ Γ, Ordinary t
abbrev ProperCtx (d : List Kind) (Γ : List Ty) := ∀ t ∈ Γ, HasKind d t .star
abbrev Align (g Γ : List Ty) := ∀ {i : Nat} {a}, g[i]? = some a →
  ∃ t, Γ[i]? = some t ∧ Conv t a

theorem Spine.ordinary (s : Spine d g Γ m a) (ok : OrdinaryCtx Γ) : Ordinary a := by
  induction s with
  | var look => exact ok _ (List.mem_of_getElem? look)
  | app _ _ ih => cases ih with | arr _ r => exact r

theorem Spine.proper (s : Spine d g Γ m a) (ok : ProperCtx d Γ) : HasKind d a .star := by
  induction s with
  | var look => exact ok _ (List.mem_of_getElem? look)
  | app _ _ ih => cases ih with | arr _ r => exact r

private def headType (Γ : List Ty) : Term → Option Ty
  | .var i => Γ[i]?
  | .lam _ => none
  | .app f _ => (headType Γ f).bind fun | .arr _ b => some b | _ => none

private theorem Spine.result (s : Spine d g Γ m a) : headType Γ m = some a := by
  induction s with
  | var look => exact look
  | app _ _ ih => simp only [headType, ih, Option.bind_some]

private theorem head_shift (Γ : List Ty) (m : Term) :
    headType (Γ.map (Ty.rename Nat.succ)) m = (headType Γ m).map (Ty.rename Nat.succ) := by
  induction m with
  | var => exact List.getElem?_map
  | lam => rfl
  | app f u ih _ =>
    simp only [headType, ih]
    cases headType Γ f with
    | none => rfl
    | some a => cases a <;> rfl

private theorem Spine.sub (p : Spine d g Γ m a) (env : LocalSubstitution.Valid d e s) :
    Spine e (g.map (Ty.subst s)) (Γ.map (Ty.subst s)) m (a.subst s) := by
  induction p with
  | var look => exact .var (Finite.map_getElem? _ look)
  | app _ h ih => exact .app ih (PointwiseSource.substitute_types h env)

private def filler : Kind → Ty
  | .star => Rigid.unitTy
  | .arr k j => .abs k (filler j)

private theorem filler_kind (d : List Kind) (k : Kind) : HasKind d (filler k) k := by
  induction k generalizing d with
  | star => exact .all (.arr (.var rfl) (.var rfl))
  | arr k j _ ih => exact .abs (ih _)

private theorem rename_ordinary (h : Ordinary a) (r : Nat → Nat) : Ordinary (a.rename r) := by
  induction h with
  | var => exact .var
  | arr _ _ l rr => exact .arr l rr

private theorem under_gen (p : Spine (k :: d) (g.map (Ty.rename Nat.succ)) (Γ.map (Ty.rename Nat.succ)) m a)
    (reach : Covered a t) : ∃ b, Spine d g Γ m b ∧ Covered b (.all k t) := by
  have eq := p.result
  rw [head_shift] at eq
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  have out := p.sub (LocalSubstitution.single_valid (filler_kind d k))
  rw [reopen, reopen, StateTransition.drop_rename] at out
  exact ⟨_,out,.all reach .refl⟩

/-- Drop all administrative typing rules around a variable-headed term.
The arguments are unchanged and have source derivations at ordinary types. -/
theorem expose (h : HasType d g m t) (hn : Neutral m) {Γ : List Ty}
    (ordinary : OrdinaryCtx Γ) (proper : ProperCtx d Γ) (align : Align g Γ) :
    ∃ b, Spine d g Γ m b ∧ Covered b t := by
  induction h generalizing Γ with
  | var look _ =>
    obtain ⟨t,h,cv⟩ := align look
    exact ⟨t, .var h, .same cv⟩
  | lam => cases hn
  | app hf hu ih _ =>
    cases hn with
    | app nf =>
      obtain ⟨s,sp,cv⟩ := ih nf ordinary proper align
      obtain ⟨a,b,rfl,dom,cod⟩ := cv.arrow (sp.ordinary ordinary)
      have hk := sp.proper proper
      cases hk with
      | arr ha _ => exact ⟨_, .app sp (.conv hu dom ha), .same cod⟩
  | @gen k d m b g body ih =>
    obtain ⟨a,sp,cv⟩ := ih hn (Γ := Γ.map (Ty.rename Nat.succ)) (by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact rename_ordinary (ordinary _ hv) _) (by
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact ProducersSyntax.omega_rename (proper _ hv) (fun {_ _} look => look)) (by
      intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp look
      obtain ⟨a,ha,cv⟩ := align hv
      exact ⟨_,Finite.map_getElem? _ ha,ConversionNormal.convRename cv Nat.succ⟩)
    exact under_gen sp cv
  | inst _ _ ih =>
    obtain ⟨b,sp,cv⟩ := ih hn ordinary proper align
    exact ⟨b,sp,cv.inst (sp.ordinary ordinary) _⟩
  | conv _ cv _ ih =>
    obtain ⟨b,sp,prior⟩ := ih hn ordinary proper align
    exact ⟨b,sp,prior.conv cv⟩

end FrontierResearch.Lowering.NormalSpine
