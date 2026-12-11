import FrontierResearch.Lowering.OmegaConstructorSound
import FrontierResearch.Lowering.ProbeSelfCalls
import FrontierResearch.Lowering.UniformArrowOperand

/-! A single first-order constructor, however many inputs it accepts,
cannot produce two independent proper variables from closed expressions.
The three values used below are 0 for a composite and 1,2 for the two
fresh variables. The argument applies to unrestricted type conversion. -/
namespace FrontierResearch.Lowering.ProbeWidth
open Problem5 Problem5.Omega OmegaConstructorModel OmegaConstructorSound

private def zero : (k : Kind) → Sem Nat k
  | .star => (0 : Nat)
  | .arr _ j => fun _ => zero j

private def model : Model Nat := ⟨fun _ _ => 0,fun _ _ => 0,zero⟩

private def Related : (k : Kind) → Sem Nat k → Sem Nat k → Prop
  | .star => fun x y => x ≠ (1 : Nat) ∨ y ≠ (2 : Nat)
  | .arr i j => fun f g => ∀ x y, Related i x y → Related j (f x) (g y)

private def Avoid (n : Nat) : (k : Kind) → Sem Nat k → Prop
  | .star => fun x => x ≠ n
  | .arr i j => fun f => ∀ x, Avoid n i x → Avoid n j (f x)

/-- A first-order argument is a proper type. If inputs avoid 1 on
the left and 2 on the right then they are automatically related. -/
private theorem split (hk : F1.FirstKind k) {f g : Sem Nat k} (h : Related k f g) :
    Avoid 1 k f ∨ Avoid 2 k g := by
  induction k with
  | star => exact h
  | arr i j _ ih =>
    cases i with
    | arr => cases hk.ok
    | star =>
      have fj : F1.FirstKind j := ⟨by simpa [F1.firstKind] using hk.ok⟩
      apply Classical.or_iff_not_imp_left.mpr
      intro fail
      intro y hy
      apply Classical.byContradiction
      intro bad
      apply fail
      intro x hx
      exact (ih fj (h x y (Or.inl hx))).resolve_right bad

private theorem related (ht : HasKind d t k) (ρ σ : KEnv Nat d)
    (env : ∀ {i j} (pos : d[i]? = some j), Related j (lookup ρ pos) (lookup σ pos)) :
    Related k (interp_of_kind model ρ ht) (interp_of_kind model σ ht) := by
  induction ht with
  | var pos => rw [interp_var ρ pos,interp_var σ pos]; exact env pos
  | arr a b =>
    rw [interp_arr ρ a b,interp_arr σ a b]
    exact Or.inl (show (0 : Nat) ≠ 1 by decide)
  | all a =>
    rw [interp_all ρ a,interp_all σ a]
    exact Or.inl (show (0 : Nat) ≠ 1 by decide)
  | abs a ih =>
    rw [interp_abs ρ a,interp_abs σ a]
    intro x y rel
    apply ih (.cons x ρ) (.cons y σ)
    intro i j pos
    cases i with
    | zero => cases pos; exact rel
    | succ i =>
      rw [lookup_succ (ρ := ρ) (i := i) pos x,lookup_succ (ρ := σ) (i := i) pos y]
      exact env pos
  | app f a ih left =>
    rw [interp_app ρ f a,interp_app σ f a]
    exact ih ρ σ env _ _ (left ρ σ env)

private theorem avoid (hn : n ≠ 0) (ht : HasKind d t k) (ρ : KEnv Nat d)
    (env : ∀ {i j} (pos : d[i]? = some j), Avoid n j (lookup ρ pos)) :
    Avoid n k (interp_of_kind model ρ ht) := by
  induction ht with
  | var pos => rw [interp_var ρ pos]; exact env pos
  | arr a b => rw [interp_arr ρ a b]; exact Ne.symm hn
  | all a => rw [interp_all ρ a]; exact Ne.symm hn
  | abs a ih =>
    rw [interp_abs ρ a]
    intro x ok
    apply ih (.cons x ρ)
    intro i j pos
    cases i with
    | zero => cases pos; exact ok
    | succ i => rw [lookup_succ (ρ := ρ) (i := i) pos x]; exact env pos
  | app f a ih left =>
    rw [interp_app ρ f a]
    exact ih ρ env _ (left ρ env)

private abbrev D := [Kind.star,Kind.star]
private def fresh : KEnv Nat D := .cons (2 : Nat) (.cons (1 : Nat) .nil)

private theorem either (hk : F1.FirstKind k) (hf : HasKind D f k) :
    Avoid 1 k (interp_of_kind model fresh hf) ∨ Avoid 2 k (interp_of_kind model fresh hf) := by
  apply split hk
  apply related
  intro i j pos
  match i with
  | 0 => cases pos; exact Or.inl (show (2 : Nat) ≠ 1 by decide)
  | 1 => cases pos; exact Or.inr (show (1 : Nat) ≠ 2 by decide)
  | i+2 => simp [D] at pos

private theorem misses (hn : n ≠ 0) (ks : SubKinds [k] D s)
    (safe : Avoid n k (interp_of_kind model fresh (ks (i := 0) rfl)))
    (ha : HasKind [k] a .star) :
    interp_of_kind model fresh (LocalKinding.kind_subst ha ks) ≠ (n : Nat) := by
  let f := interp_of_kind model fresh (ks (i := 0) (k := k) rfl)
  let env : KEnv Nat [k] := .cons f .nil
  have agree : Agrees model ks env fresh := by
    intro i j pos
    cases i with
    | zero => cases pos; rfl
    | succ i => simp at pos
  rw [interp_subst ha ks env fresh agree]
  apply avoid hn ha env
  intro i j pos
  cases i with
  | zero => cases pos; exact safe
  | succ i => simp at pos

/-- The two expressions can be unrelated. Only their shared closed
interface, consisting of one first-order variable, matters. -/
theorem no_pair (hk : F1.FirstKind k) (ha : HasKind [k] a .star)
    (hb : HasKind [k] b .star) (ks : SubKinds [k] [.star,.star] s)
    (x : Conv (a.subst s) (.var 1)) (y : Conv (b.subst s) (.var 0)) : False := by
  rcases either hk (ks (i := 0) rfl) with left | right
  · apply misses (by decide : (1 : Nat) ≠ 0) ks left ha
    exact (interp_conv (M := model) (LocalKinding.kind_subst ha ks) (.var rfl) x fresh).trans
      (interp_var fresh (i := 1) rfl)
  · apply misses (by decide : (2 : Nat) ≠ 0) ks right hb
    exact (interp_conv (M := model) (LocalKinding.kind_subst hb ks) (.var rfl) y fresh).trans
      (interp_var fresh (i := 0) rfl)

open ArrowPrefixes UniformArrowOperand

/-- Normalize the two outer constructors while preserving their kind. -/
theorem expose (kp : HasKind [] p .star) (h : Has [k] p) :
    ∃ a b, HasKind [] (.all k (.arr a b)) .star ∧
      Conv p (OpenObservations.quantify [k] (.arr a b)) := by
  obtain ⟨l,r,cv⟩ := h
  let np := ConversionKeys.key kp
  obtain ⟨_,left,right⟩ := ConversionCore.convJoin (cv.sym.trans np.property.2)
  obtain ⟨_,all,inside⟩ := TraceLowering.star_all left
  obtain ⟨a,b,root,_,_⟩ := TraceLowering.star_arrow inside
  have norm : np.val = .all k (.arr a b) := by
    exact (ConversionNormal.normalStarEq np.property.1 right).symm.trans
      (all.trans (congrArg (Ty.all k) root))
  have body : HasKind [] (.all k (.arr a b)) .star := norm ▸ LocalKinding.key_kind kp
  have eq : Conv p (OpenObservations.quantify [k] (.arr a b)) := by
    change Conv p (.all k (.arr a b))
    rw [← norm]
    exact np.property.2
  exact ⟨a,b,body,eq⟩

/-- Arbitrary Fω lookups from a closed arrow declaration under one
first-order binder cannot supply the universal arrow. -/
theorem no_universal (hk : F1.FirstKind k) (kp : HasKind [] p .star) (h : Has [k] p)
    (use : HasType [] [p] (.var 0) scheme) : False := by
  obtain ⟨a,b,body,eq⟩ := expose kp h
  have ks : F1.HasKind [] scheme .star := .all (.all (.arr (.var rfl) (.var rfl)))
  obtain ⟨ds,xs,u,v,_,args,_,_,one,two,res⟩ := ArrowRequests.extract kp eq use ks
  obtain ⟨rfl,cx,cy⟩ := ArrowPrefixes.parts (s := [.star,.star])
    (c := .var 1) (d := .var 0) res
  have sub : SubKinds [k] [.star,.star] (FiniteClients.prefixSub xs) := by
    intro i j pos
    cases i with
    | zero =>
      cases pos
      exact SimultaneousInputs.valid args (i := 0) rfl
    | succ i => simp at pos
  cases body with
  | all inside =>
    cases inside with
    | arr ka kb => exact no_pair hk ka kb sub (one.trans cx) (two.trans cy)

end FrontierResearch.Lowering.ProbeWidth
