import TLCA12.PatternCollect

/-! Basic reductions for a lower bound on a single comparison. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}
namespace Small
open Form

theorem swap {c d : Form X} (h : Solvable [(.arr a b,.arr c d)] r) :
    Solvable [(.arr b a,.arr d c)] r := by
  obtain ⟨K,f,s,t,u,ok,fs,ft,g,x⟩ := h
  refine ⟨K,f,s,t,u,ok,fs,ft,g,?_⟩
  intro l m e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  exact arrow.mpr (arrow.mp (x _ _ List.mem_cons_self)).symm

theorem right {f : X → Ty K} {t : KSub K K}
    (d : Bounded 0 K) (ok : ∀ x, (f x).Fits 0) (ft : KSub.Fits 0 t)
    (h : a.read f = (b.read f).sub t) : Solvable [(a,b)] 0 := by
  refine ⟨K,f,KSub.identity,t,d,ok,fun ⦃_⦄ _ l => l,ft,?_,?_⟩
  · intro Y; rw [Con.sub_id,Con.sub_id]; exact .refl _
  · intro l m e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    rw [Con.sub_id,h]; exact .refl _

theorem linear {x y : X} (h : x ≠ y) (a b : Form X) :
    Solvable [(.arr a b,.arr (.hole x) (.hole y))] 0 := by
  classical
  let f (v : X) : Ty [.star,.star] := if v = x then .var .top else .var (.old .top)
  have all (v : X) : (f v).Fits 0 := by unfold f; split <;> exact Nat.le_refl _
  let t : KSub [.star,.star] [.star,.star] := fun ⦃_⦄ q =>
    match q with
    | .top => a.read f
    | .old .top => b.read f
    | .old (.old z) => nomatch z
  refine right (t := t) ?_ all ?_ ?_
  · intro j e
    simp at e
    rw [e]
    exact Nat.le_refl _
  · intro j q _
    cases q with
    | top => exact Form.read.ok all _
    | old q =>
      cases q with
      | top => exact Form.read.ok all _
      | old z => cases z
  · change _ = Con.arr ((f x).sub t) ((f y).sub t)
    have a₁ : f x = .var .top := by simp [f]
    have b₁ : f y = .var (.old .top) := by simp [f,Ne.symm h]
    rw [a₁,b₁]
    rfl

theorem leaves (w x y z : X) :
    Solvable [(.arr (.hole w) (.hole x),.arr (.hole y) (.hole z))] 0 :=
  right (t := KSub.identity) (K := []) (f := fun _ => defaultTy _)
    (by simp [Bounded]) (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩) (fun ⦃_⦄ _ a => a) rfl

end Small

end Pairs
end TLCA12.Offset.Pattern
