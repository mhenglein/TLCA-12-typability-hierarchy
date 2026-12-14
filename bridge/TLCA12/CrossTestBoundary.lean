import TLCA12.CrossTestMany

/-! Exact wiring boundary for pairs and for all finite families. One
letter and two syntax nodes suffice when the condition fails. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Network PairShape Adapter PairShape.Probe

private theorem endPower (G : Diagram V E X) (D : Alphabet X) (x : X)
    (p : List E) (n : Nat) (le : p.length ≤ n) :
    Path D (withWords G [] [x]).give (withWords G [] [x]).take
      p (List.replicate (n-p.length) x) (List.replicate n x) := by
  induction p with
  | nil => simp only [List.length_nil,Nat.sub_zero]; exact .refl _
  | cons e p ih =>
    rw [List.length_cons] at le ⊢
    refine ⟨_,⟨_,.refl _,?_⟩,ih (by omega)⟩
    have eq : n - p.length = (n - (p.length + 1)) + 1 := by omega
    rw [eq,List.replicate_succ]
    exact .refl _

theorem uniformPairs (G : Diagram V E X) (D : Alphabet X) (x : X) :
    Pairs D (withWords G [] [x]) := by
  intro p q _
  have h := endPower G D x p (max p.length q.length) (Nat.le_max_left ..)
  have g := endPower G D x q (max p.length q.length) (Nat.le_max_right ..)
  exact ⟨_,_,_,h,g⟩

theorem obstruction (G : Diagram V E X) (bad : ¬ Heights G.d) (D : Alphabet X) (x : X) :
    Families D (withWords G [] [x]) ∧
    ∃ m : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2) ∧
      (∀ i, At D i (withWords G [] [x]) (fun v => some (m v))) ∧
      ¬ Unbounded G.d (fun v => some (m v)) := by
  classical
  obtain ⟨m,n,no,yes⟩ := universal_small G bad
  refine ⟨families_iff.mpr (uniformPairs G D x),m,n,?_,no⟩
  intro i
  apply (yes _ D _ _ i).mpr
  rintro ⟨w,h⟩
  have ne := LongPath.same_length h
  simp at ne

def ExactOnPairs (G : Diagram V E X) (r : Nat) :=
  ∀ (Y : Type) (F : Alphabet Y) (a b : E → List Y),
    let H := Diagram.mk G.slots G.src a b
    FiniteInputs H → ((∀ m, At F r H m ↔ AtOrder r G.d m) ↔ Pairs F H)

theorem boundary (G : Diagram V E X) (r : Nat) :
    ExactOnPairs G r ↔ Heights G.d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨all,m,_,yes,no⟩ := obstruction (withWords G [] [()]) bad (freeLetters Unit) ()
    have eq := (h Unit (freeLetters Unit) (fun _ => []) (fun _ => [()])
      ⟨[[()]],fun _ => List.mem_cons_self⟩).mpr (families_iff.mp all)
    exact no ((eq _).mp (yes r)).omega
  · intro ht Y F a b H fin
    exact sharing fin (shortHeights F ht) (At F r H) (fun _ g => g.test) (fun _ g => g)

end TLCA12.Offset.CrossTest
