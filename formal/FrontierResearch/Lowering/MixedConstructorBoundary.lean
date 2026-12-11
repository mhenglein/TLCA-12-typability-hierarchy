import FrontierResearch.Lowering.Rigid
import FrontierResearch.Lowering.LocalKinding
import FrontierResearch.Lowering.TraceLowering
import FrontierResearch.Lowering.SpliceOmega

/-! No single Fω substitution for H can supply two independent slots at the identity and constant inputs. -/
namespace FrontierResearch.Lowering.MixedConstructorBoundary
open Problem5 Problem5.Omega ConversionCore ConversionNormal

private abbrev unary : Kind := Rigid.unary
private abbrev high : Kind := Rigid.high
private abbrev bodyCtx : List Kind := [unary, unary, .star]
private abbrev outerCtx : List Kind := [unary, .star]

private abbrev idInput : Ty := .abs .star (.var 0)

/- The constant constructor λZ.A, in the outer context [S,A]. -/
private abbrev constA : Ty := .abs .star (.var 2)

private abbrev aInOuter : Ty := .var 1
private abbrev saInOuter : Ty := .app (.var 0) (.var 1)

private theorem body_lookup_cases {i : Nat} {k : Kind}
    (h : bodyCtx[i]? = some k) :
    (i = 0 ∧ k = unary) ∨ (i = 1 ∧ k = unary) ∨ (i = 2 ∧ k = .star) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have small : i < 3 := by simpa [bodyCtx] using lt
  have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases positions with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, eq.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, eq.symm⟩)
  · exact Or.inr (Or.inr ⟨rfl, eq.symm⟩)

private theorem starVar {v : Ty} (h : Star (.var i) v) : v = .var i := by
  induction h with
  | refl => rfl
  | tail _ step ih => subst_vars; cases step; rfl

private theorem starRigid {v : Ty} (h : Star (.app (.var i) a) v) :
    ∃ b, v = .app (.var i) b ∧ Star a b := by
  induction h with
  | refl => exact ⟨_, rfl, .refl⟩
  | tail _ step ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    cases step with
    | app hf hb => cases hf; exact ⟨_, rfl, .tail hab hb⟩

private theorem rigid_not_var (h : Conv (.app (.var i) a) (.var j)) : False := by
  obtain ⟨w, left, right⟩ := convJoin h
  obtain ⟨x, hw, _⟩ := starRigid left
  have hv : w = .var j := starVar right
  cases hw.symm.trans hv

private theorem arrow_not_var (h : Conv (.arr a b) (.var i)) : False := by
  obtain ⟨w, left, right⟩ := convJoin h
  obtain ⟨x, y, hw, _, _⟩ := TraceLowering.star_arrow left
  have hv : w = .var i := starVar right
  cases hw.symm.trans hv

private theorem all_not_var (h : Conv (.all k a) (.var i)) : False := by
  obtain ⟨w, left, right⟩ := convJoin h
  obtain ⟨x, hw, _⟩ := TraceLowering.star_all left
  have hv : w = .var i := starVar right
  cases hw.symm.trans hv

private theorem no_function_head : ∀ (d : List Kind),
    (∀ {i : Nat} {q j : Kind}, d[i]? = some (Kind.arr q j) → j = Kind.star) →
    ∀ (f : Ty), ∀ {q j : Kind}, HasKind d f (Kind.arr q j) →
      (∃ q' k', j = Kind.arr q' k') → BetaNormal f →
      (∀ k b, f ≠ .abs k b) → False := by
  intro d atoms f
  induction f with
  | var i =>
      intro q j hf higher _ _
      cases hf with
      | var look =>
          obtain hj := atoms (i := i) (q := q) (j := j) look
          obtain ⟨q', k', hj'⟩ := higher
          cases hj
          cases hj'
  | abs k b ih =>
      intro q j _ _ _ noAbs
      exact False.elim (noAbs _ _ (by rfl))
  | arr a b ihA ihB =>
      intro q j hf _ _ _
      cases hf
  | all k b ih =>
      intro q j hf _ _ _
      cases hf
  | app f a ihF ihA =>
      intro q j hf higher hn noAbs
      cases hf with
      | app hF hA =>
        cases hn with
        | app nF nA noF =>
            exact ihF hF ⟨q, j, rfl⟩ nF noF

private theorem body_atoms {i : Nat} {q j : Kind} (look : bodyCtx[i]? = some (Kind.arr q j)) :
    j = Kind.star := by
  rcases body_lookup_cases look with ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩
  · cases eq; rfl
  · cases eq; rfl
  · cases eq

private theorem unary_head (f : Ty) (hf : HasKind bodyCtx f (.arr k .star))
    (hn : BetaNormal f) (noAbs : ∀ k b, f ≠ .abs k b) :
    f = .var 0 ∨ f = .var 1 := by
  cases f with
  | var i =>
      cases i with
      | zero => exact .inl rfl
      | succ i =>
        cases i with
        | zero => exact .inr rfl
        | succ i =>
            cases hf with
            | var look => exact False.elim (by
                rcases body_lookup_cases look with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, eq⟩
                · omega
                · omega
                · cases eq)
  | abs k b => exact (noAbs k b rfl).elim
  | arr a b => cases hf
  | all k b => cases hf
  | app f a =>
      cases hf with
      | app hF hA =>
        cases hn with
        | app nF nA noF =>
            exact (no_function_head bodyCtx body_atoms f hF ⟨_, _, rfl⟩ nF noF).elim

private theorem outer_lookup_cases {i : Nat} {k : Kind}
    (h : outerCtx[i]? = some k) :
    (i = 0 ∧ k = unary) ∨ (i = 1 ∧ k = .star) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have small : i < 2 := by simpa [outerCtx] using lt
  have positions : i = 0 ∨ i = 1 := by omega
  rcases positions with rfl | rfl
  · exact Or.inl ⟨rfl, eq.symm⟩
  · exact Or.inr ⟨rfl, eq.symm⟩

private theorem outer_atoms {i : Nat} {q j : Kind} (look : outerCtx[i]? = some (Kind.arr q j)) :
    j = Kind.star := by
  rcases outer_lookup_cases look with ⟨_, eq⟩ | ⟨_, eq⟩
  · cases eq; rfl
  · cases eq

private theorem high_normal_abs (t : Ty) (ht : HasKind outerCtx t high)
    (hn : BetaNormal t) :
    ∃ b, t = .abs unary b ∧ HasKind bodyCtx b .star ∧ BetaNormal b := by
  cases t with
  | var i =>
      cases ht with
      | var look =>
          rcases outer_lookup_cases look with ⟨_, eq⟩ | ⟨_, eq⟩
          · cases eq
          · cases eq
  | abs k b =>
      cases ht with
      | abs hb =>
          cases hn with
          | abs nb => exact ⟨b, by rfl, hb, nb⟩
  | arr a b => cases ht
  | all k b => cases ht
  | app f a =>
      cases ht with
      | app hf ha =>
          cases hn with
          | app nf na noAbs =>
              exact (no_function_head outerCtx outer_atoms f hf ⟨_, _, rfl⟩ nf noAbs).elim

private theorem instantiate_f_constA (a : Ty) :
    Conv (instantiate (.app (.var 0) a) constA) aInOuter := by
  change Conv (.app constA (instantiate a constA)) aInOuter
  exact .beta

/- Main obstruction.  The body is normal and well-kinded in [F,S,A].  The
   first probe is I and the second is λZ.A. -/
theorem no_mixed_body (b : Ty) (hb : HasKind bodyCtx b .star) (hn : BetaNormal b) :
    ¬ (Conv (instantiate b idInput) aInOuter ∧
      Conv (instantiate b constA) saInOuter) := by
  intro equations
  cases b with
  | var i =>
      cases i with
      | zero => cases hb with | var look => simp [bodyCtx] at look
      | succ i =>
        cases i with
        | zero => cases hb with | var look => simp [bodyCtx] at look
        | succ i =>
          cases i with
          | zero =>
              exact rigid_not_var equations.2.sym
          | succ i => cases hb with | var look => simp [bodyCtx] at look
  | arr a c =>
      exact arrow_not_var equations.1
  | all k c =>
      exact all_not_var equations.1
  | abs k c =>
      cases hb
  | app f a =>
      cases hb with
      | app hf ha =>
        cases hn with
        | app nf na noAbs =>
          obtain hF | hS := unary_head f hf nf noAbs
          · subst f
            exact rigid_not_var ((instantiate_f_constA a).sym.trans equations.2).sym
          · subst f
            exact rigid_not_var (equations.1)

/- The normal-form step removes the extra syntactic premise from
   `no_mixed_body`. -/
theorem no_mixed (t : Ty) (ht : HasKind outerCtx t high) :
    ¬ (Conv (.app t idInput) aInOuter ∧
      Conv (.app t constA) saInOuter) := by
  intro equations
  let n := ConversionKeys.key ht
  have nk : HasKind outerCtx n.val high := LocalKinding.key_kind ht
  obtain ⟨b, shape, hb, hn⟩ := high_normal_abs n.val nk n.property.1
  have source : Conv t n.val := n.property.2
  have left : Conv (.app n.val idInput) aInOuter :=
    (Conv.app source .refl).sym.trans equations.1
  have right : Conv (.app n.val constA) saInOuter :=
    (Conv.app source .refl).sym.trans equations.2
  rw [shape] at left right
  exact no_mixed_body b hb hn ⟨(Conv.beta).sym.trans left, (Conv.beta).sym.trans right⟩

/-- Extra unconstrained parameters cannot help. Give each a closed constructor
of its declared kind while leaving S and A free. -/
theorem no_mixed_with_parameters (ht : HasKind (unary :: .star :: tail) t high) :
    ¬ (Conv (.app t idInput) aInOuter ∧ Conv (.app t constA) saInOuter) := by
  let s : Nat → Ty := fun | 0 => .var 0 | 1 => .var 1 | i+2 => SpliceOmega.filler (tail[i]?.getD .star)
  have valid : ∀ {i k}, (unary :: .star :: tail)[i]? = some k → HasKind outerCtx (s i) k := by
    intro i k look
    cases i with
    | zero => exact .var look
    | succ i => cases i with
      | zero => exact .var (i := 1) look
      | succ i =>
        change tail[i]? = some k at look
        simp only [s,look,Option.getD_some]
        exact SpliceOmega.filler_kind _ _
  rintro ⟨left,right⟩
  exact no_mixed _ (LocalKinding.kind_subst ht valid) ⟨Rigid.raw_sub left s,Rigid.raw_sub right s⟩

end FrontierResearch.Lowering.MixedConstructorBoundary
