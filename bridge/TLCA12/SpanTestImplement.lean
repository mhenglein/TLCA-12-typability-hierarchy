import TLCA12.SpanTestBlocks

/-! On the common types the finite block substitutions realize the two actions exactly. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

variable {w : Tree.Pair X}

theorem freeClosed (v : Solution w) (z : Name X) : Closed 0 (onFree v.ρ z) := by
  cases z with
  | inl x => exact (closed_act (s := freeName) (fun _ => trivial) _ 0).mpr (v.okρ x)
  | inr => trivial

theorem boundClosed (v : Solution w) (z : Name X) : Closed 0 (onBound v.θ z) := by
  cases z with
  | inl => trivial
  | inr x => exact (closed_act (s := boundName) (fun _ => trivial) _ 0).mpr (v.okθ x)

theorem olderEffect (xs : List (Label X)) (ρ : Action (Label X)) (z : Name X) (e : label z ∈ xs) :
    (names xs z).sub (extend (onOlder xs ρ) (kinds xs)) = write (names xs) (onFree ρ z) := by
  cases z with
  | inl x =>
    change x ∈ xs at e
    rw [names,extend.weaken,onOlder,fill.atSlot _ _ e,write.ren,onFree,
      write.actTree _ (a := freeName) (fun _ => trivial)]
    rfl
  | inr x => exact slot.keep _ _ x

theorem newerEffect (xs : List (Label X)) (θ : Action (Label X)) (z : Name X) (e : label z ∈ xs) :
    (names xs z).sub (onNewer xs θ) = write (names xs) (onBound θ z) := by
  cases z with
  | inl x => exact (onNewer.fixes xs θ).weaken _
  | inr x =>
    change x ∈ xs at e
    rw [names,onNewer,fill.atSlot _ _ e,onBound,write.actTree _ (a := boundName) (fun _ => trivial)]
    rfl

theorem freeEq (v : Solution w) (x : X) :
    (write (names (support v)) (v.f x)).sub
      (extend (onOlder (support v) v.ρ) (kinds (support v))) =
      write (names (support v)) (Tree.act v.h (w.t x)) := by
  rw [v.receive]
  exact implements v _ _ _ (freeClosed v) (olderEffect _ _) x

theorem boundEq (v : Solution w) (x : X) :
    (write (names (support v)) (v.f x)).sub (onNewer (support v) v.θ) =
      write (names (support v)) (Tree.act v.h (w.s x)) := by
  rw [v.supply]
  exact implements v _ _ _ (boundClosed v) (newerEffect _ _) x

end TLCA12.Offset.SpanTest
