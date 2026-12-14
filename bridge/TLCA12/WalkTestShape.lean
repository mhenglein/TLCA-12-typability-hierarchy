import TLCA12.WalkTestProgram

/-! Take the suffixes of the internally reversed lists.
This operation is on port names only. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable {ps ms : List (List E)}

def tails : List E → List (List E)
  | [] => [[]]
  | e::p => (e::p) :: tails p

def histories (ms : List (List E)) := ms.flatMap tails

structure Covers (ps ms : List (List E)) : Prop where
  full : ∀ p ∈ ms, p ∈ ps
  tail : ∀ {e p}, e::p ∈ ps → p ∈ ps

private theorem tail_mem (p : List E) : p ∈ tails p := by
  cases p <;> simp [tails]

private theorem tail_closed {q : List E} (mem : e :: p ∈ tails q) : p ∈ tails q := by
  induction q with
  | nil => simp [tails] at mem
  | cons x q ih =>
    rw [tails] at mem ⊢
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp mem with eq|h
    · cases eq; exact tail_mem _
    · exact ih h

theorem covers (ms : List (List E)) : Covers (histories ms) ms := by
  constructor
  · exact fun p h => List.mem_flatMap.mpr ⟨_,h,tail_mem p⟩
  · intro e p h
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨q,hq,tail_closed h⟩

def Clear [DecidableEq E] (D : Alphabet X) (G : Diagram V E X) (ms : List (List E)) :=
  ∀ p ∈ ms, ∀ v, live G v p → ∀ t, ¬ ends D G p t

theorem clear_iff [DecidableEq E] :
    Clear D G ms ↔ ∀ p ∈ ms, ¬ feasible D G p.reverse := by
  simp only [Clear,feasible_iff,not_exists,not_and]
  exact ⟨fun h p m v t l => h p m v l t,fun h p m v l t => h p m v t l⟩

end TLCA12.Offset.WalkTest
