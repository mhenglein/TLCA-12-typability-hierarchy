import TLCA12.Normalize

/-! Inhabited regression tests for both boundaries of the comparison. -/
namespace TLCA12.Controls
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega

/-- Index 0 is unused. The open term reads index 1 at the application of
an order-two constructor to a unary constructor. -/
private def high : Kind := .arr (.arr .star .star) .star
private def applied : Ty := .app (.var 0) (.abs .star (.var 0))
private theorem hk : HasKind [high] applied .star := .app (.var rfl) (.abs (.var rfl))

theorem openInput : ∃ g b, List.length g = 2 ∧ (∀ t ∈ g, F1.HasKind [.star] t .star) ∧
    F1.HasType [.star] g (.var 1) b := by
  have src : HasType [high] [applied, applied] (.var 1) applied := .var rfl hk
  exact lower (fun t ht => by simp at ht; subst t; exact hk) src

/-- Use the same declaration twice, once instantiated at itself. -/
theorem polymorphic : F1.Typable Term.selfApp := by
  let u := Ty.all .star (.arr (.var 0) (.var 0))
  have ku : HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))
  have x : HasType [] [u] (.var 0) (.all .star (.arr (.var 0) (.var 0))) := .var rfl ku
  have xx : HasType [] [u] (.app (.var 0) (.var 0)) u := .app (.inst x ku) x
  exact collapse _ ⟨[], [], _, by simp, .lam ku xx⟩

/-- The argument at 57 is out of scope, even though β erases it. -/
private def junk : Ty := .app (.abs .star (.var 1)) (.var 57)

theorem illKinded : ¬ HasKind [.star] junk .star := by
  intro h
  cases h with
  | app _ x => cases x with
    | var e => cases e

theorem detour : F1.Typable (.var 0) := by
  have erase : Conv junk (.var 0) := .beta
  have src : HasType [.star] [.var 0] (.var 0) (.var 0) := .var rfl (.var rfl)
  have h := HasType.conv src (.trans (.sym erase) erase) (.var rfl)
  exact collapse _ ⟨_, _, _, fun t ht => by simp at ht; subst t; exact .var rfl, h⟩

/-- Instantiation at H X when H is binary. H X still expects one more
argument. The second term slot is unused and must also be translated. -/
private abbrev bin := Kind.arr .star (.arr .star .star)
private abbrev d : List Kind := [bin, .star]
private abbrev q := Ty.all (.arr .star .star) (.app (.var 0) (.var 2))
private abbrev two := Ty.app (.app (.var 0) (.var 1)) (.var 1)

theorem partialApplication :
    ∃ (Δ : FomegaCollapse.Ctx (Connectives d)) (B : FomegaCollapse.Ty (Connectives d)),
      FomegaCollapse.Has Δ (.var 0) B ∧ F1.Conv d .star two (normalRead d B) ∧
      Δ.length = 2 ∧ ∀ (i : Nat) t, [q, Ty.var 1][i]? = some t →
        ∃ T, Δ[i]? = some T ∧ F1.Conv d .star t (normalRead d T) := by
  have k : F1.HasKind d q .star := .all (.app (.var rfl) (.var rfl))
  have f : F1.HasKind d (.app (.var 0) (.var 1)) (.arr .star .star) :=
    .app (.var rfl) (.var rfl)
  have t : F1.HasType d [q, .var 1] (.var 0) q := .var rfl k
  have ht : F1.HasType d [q, .var 1] (.var 0) two := .inst t f
  apply toSaturated _ ht
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact k
  · exact .var rfl

end TLCA12.Controls
