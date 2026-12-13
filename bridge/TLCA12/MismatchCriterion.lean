import TLCA12.MismatchRealize
import TLCA12.MismatchBlend
import TLCA12.WalkNormalHierarchy

/-! Exact descent for the one-slot variable comparison. Only the
incompatible case uses the translation through the doubled call. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse Scheme Return Network

variable {X : Type} {D : Alphabet X} {u v : List X} {r i : Nat}
  {m : Tm}

theorem select (h : Ordinary i 0 (twice m)) : Selected m := by
  obtain ⟨T,g⟩ := lower_twice h
  exact recover ⟨[],[],T,rfl,g⟩ Selector.links

variable [DecidableEq X]

theorem characterize (inc : ¬ Compatible D u v) (hr : 1 ≤ r) :
    Sol D r u v m ↔ Ordinary r 0 (twice m) :=
  ⟨encode,fun h => realize inc hr (select h)⟩

omit [DecidableEq X] in
theorem transport {Y : Type} [DecidableEq Y] {E : Alphabet Y} {a b : List Y}
    (inc : ¬ Compatible E a b) (hr : 1 ≤ r)
    (h : Sol D i u v m) : Sol E r a b m :=
  realize inc hr (select (encode h))

theorem descendSlot (inc : ¬ Compatible D u v) (h : Sol D i u v m) :
    Sol D 1 u v m := transport inc (Nat.le_refl _) h

theorem lower (inc : ¬ Compatible D u v) (hr : 1 ≤ r) :
    Lowers (fun i => At D i (loop u v)) r := by
  rintro p ⟨i,h⟩
  have eq : p = fun _ => p () := by funext x; cases x; rfl
  rw [eq] at h ⊢
  cases hp : p () with
  | none =>
    apply free
    refine ⟨[],fun _ => bot [],fun _ => ⟨botFits,?_⟩⟩
    intro t he
    contradiction
  | some t =>
    rw [hp] at h
    exact transport inc hr (m := t) (D := D) (u := u) (v := v) h

theorem criterion (hr : 1 ≤ r) :
    Lowers (fun i => At D i (loop u v)) r ↔ ¬ Compatible D u v := by
  refine ⟨fun down ok => ?_,fun inc => lower inc hr⟩
  apply Return.obstruct (r := r) (maximal D _) (loop_iff.mpr ok)
  exact fun t _ h => down (fun v => some (t v)) h

theorem normalCriterion (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i (loop u v)) r ↔ ¬ Compatible D u v := by
  refine ⟨fun down ok => Return.obstruct (maximal D _) (loop_iff.mpr ok) down,?_⟩
  exact fun inc t _ h => lower inc hr (fun v => some (t v)) h

theorem mismatchLowers (hr : 1 ≤ r) :
    Lowers (fun i => At allDep i (loop [false] [true])) r :=
  (criterion hr).mpr (fun h => Return.mismatch (loop_iff.mpr h))

end TLCA12.Offset.Mismatch
