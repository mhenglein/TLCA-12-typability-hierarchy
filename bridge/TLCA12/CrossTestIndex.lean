import TLCA12.CrossTestMix

/-! Index left coordinates by the suffix of the stored walk that
has been read so far. One more step removes a reversed instruction. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

def left (p q h : List E) : List (E ⊕ E) :=
  undo (p.take (p.length - h.length)) (forward q)

theorem initial (p q : List E) : left p q [] = undo p (forward q) := by
  simp [left]

theorem final (p q : List E) : left p q p = forward q := by
  simp [left,undo]

theorem head (p : List E) : p ∈ tails p := by
  cases p <;> simp [tails]

theorem tail (hp : e::h ∈ tails p) : h ∈ tails p := by
  have r : e::h ∈ histories [p] := by simpa [histories] using hp
  simpa [histories] using (WalkTest.covers [p]).tail r

theorem suffix (hp : h ∈ tails p) : ∃ l, p = l ++ h := by
  induction p with
  | nil => simp only [tails,List.mem_singleton] at hp; exact ⟨[],by simp [hp]⟩
  | cons a p ih =>
    rw [tails] at hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact ⟨[],rfl⟩
    obtain ⟨l,eq⟩ := ih mem
    exact ⟨a :: l,by simp [eq]⟩

theorem inWalk (hp : e::h ∈ tails p) : e ∈ p := by
  obtain ⟨l,rfl⟩ := suffix hp
  simp

theorem undo_one (hp : e::h ∈ tails p) :
    left p q h = Sum.inr e :: left p q (e::h) := by
  obtain ⟨l,rfl⟩ := suffix hp
  have eq : l ++ e::h = (l ++ [e]) ++ h := by simp
  have one : (l ++ e::h).take ((l ++ e::h).length - h.length) = l ++ [e] := by
    rw [eq,List.length_append,Nat.add_sub_cancel,List.take_left]
  have two : (l ++ e::h).take ((l ++ e::h).length - (e::h).length) = l := by
    rw [List.length_append,Nat.add_sub_cancel,List.take_left]
  unfold left
  rw [one,two]
  simp [undo]

end TLCA12.Offset.CrossTest
