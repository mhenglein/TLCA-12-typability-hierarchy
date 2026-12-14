import TLCA12.DecisionObserve
import TLCA12.PatternCriterion

/-! A terminating Boolean test for solvability of a presented
finite graph at any constructor order. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

structure Report (V : Type) where
  lo : Table V
  hi : Table V

def Report.safe (p : Report V) (vs : List V) :=
  vs.all fun x => !( (p.lo x x).low && (p.hi x x).low )

def Report.aligned (p : Report V) (vs : List V) :=
  vs.all fun x => vs.all fun y =>
    !( (p.lo x y).present &&
        (((p.lo x x).low && (p.hi y y).low) || ((p.hi x x).low && (p.lo y y).low)) )

namespace Input
variable [DecidableEq V] {D : Input V}

def report (D : Input V) : Report V :=
  let T := lookup .absent D.saved
  ⟨D.limits true T,D.limits false T⟩

def test (D : Input V) (r : Nat) :=
  let p := D.report
  p.safe D.vertices && (decide (0 < r) || p.aligned D.vertices)

theorem minus (fin : D.Full) (x : V) :
    (D.report.lo x x).low = true ↔ Minus D.graph x := by
  simp only [report,saved_eq fin]
  simpa [weight,Minus] using (allWalks fin true x x).low

theorem plus (fin : D.Full) (x : V) :
    (D.report.hi x x).low = true ↔ Plus D.graph x := by
  simp only [report,saved_eq fin]
  simpa [weight,Plus] using (allWalks fin false x x).low

theorem both (fin : D.Full) (x y : V) :
    (D.report.lo x y).present = true ↔ ∃ k, D.graph.Down x k y :=
  by simpa only [report,saved_eq fin] using (allWalks fin true x y).present

theorem flip_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

omit [DecidableEq V] in
theorem all_iff (fin : D.Full) (f : V → Bool) :
    D.vertices.all f = true ↔ ∀ v, f v = true :=
  List.all_eq_true.trans ⟨fun e v => e v (fin v),fun h v _ => h v⟩

theorem zeroFree (fin : D.Full) :
    D.report.safe D.vertices = true ↔ D.graph.Safe := by
  rw [safe_iff,Report.safe,all_iff fin]
  simp only [flip_iff,Bool.and_eq_true,minus fin,plus fin]

theorem signs (fin : D.Full) (s : D.graph.Safe) :
    D.report.aligned D.vertices = true ↔ D.graph.Aligned := by
  rw [aligned_iff s,Report.aligned]
  simp only [all_iff fin,flip_iff,Bool.and_eq_true,Bool.or_eq_true,
    both fin,minus fin,plus fin,not_and]

theorem correct (fin : D.Full) (r : Nat) : D.test r = true ↔ D.graph.Solution r := by
  rw [Graph.criterion fin,test]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,zeroFree fin]
  by_cases s : D.graph.Safe
  · rw [signs fin s]
  · simp [s]

end Input
end TLCA12.Offset.Pattern.Decision
