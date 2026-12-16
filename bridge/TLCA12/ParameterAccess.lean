import TLCA12.ParameterDispatch

/-! A projection consumes one fixed selector at each branch up to
its leaf. Its cost is independent of the number of other entries. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

structure Access (D : Prefix K n) (x : Slot K) where
  get : {V : List Kind} → Col V n → Con V x.1
  ok : ∀ {V} {a : Col V n}, a.Fits 2 → (get a).Fits 2
  sub : ∀ {V W} (a : Col V n) (u : KSub V W), (get a).sub u = get (a.sub u)
  size_le : ∀ {V} (a : Col V n), size (get a) ≤ size a + 6*n
  sound : ∀ {V} (a : Col V n) (s : KSub K V), Test _ a (D.write s) → Test _ (get a) (s x.2)

namespace Access

def here (x : KVar K (Reg n)) : Access (.leaf x) ⟨_,x⟩ where
  get a := a
  ok h := h
  sub _ _ := rfl
  size_le _ := Nat.le_add_right _ _
  sound _ _ e := e

def below {l r : Prefix K n} {x : Slot K} (b : Bool)
    (v : Access (if b then r else l) x) : Access (.join l r) x where
  get a := v.get (part a b)
  ok h := v.ok (part_ok h (by decide) _)
  sub a u := by rw [v.sub,part_sub]
  size_le a := by
    have h := v.size_le (part a b)
    rw [part_size] at h
    omega
  sound a s e := by
    apply v.sound
    refine chain (testApply e (bit _ b)) ?_
    have g := select_part (l.write s) (r.write s) b
    cases b <;> exact g

theorem exists_of_mem {x : Slot K} {D : Prefix K n} (h : x ∈ D.list) :
    Nonempty (Access D x) := by
  induction D with
  | vacant => cases h
  | leaf y =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨here y⟩
  | join l r u v =>
    rcases List.mem_append.mp h with a|a
    · obtain ⟨p⟩ := u a
      exact ⟨below false p⟩
    · obtain ⟨p⟩ := v a
      exact ⟨below true p⟩

end Access

end TLCA12.Offset.Pattern.Parameter.Packing
