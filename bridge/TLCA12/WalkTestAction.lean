import TLCA12.WalkTestStates

/-! Give every derivative its own type, using closed labels for
the empty and universal languages. Realize all states at once. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

open PairShape.Probe
variable {ps : List (List E)}

def Universal (q : Q D G ps) := ∀ t, q.val t

def Empty (q : Q D G ps) := ∀ t, ¬ q.val t

theorem action [DecidableEq X] (D : Alphabet X) (G : Diagram V E X) (ps : List (List E)) :
    ∃ (K : List Kind) (S : Action D 0 K) (F : Q D G ps → Con K .star),
      (∀ q, (F q).Fits 0) ∧
      (∀ q, Universal q → F q = dupTy K) ∧
      (∀ q, Empty q → F q = Fan.name K) ∧
      ∀ q w, S.run w (F q) = F (w.foldl move q) := by
  classical
  obtain ⟨qs,total⟩ := enumerate D G ps
  let L := slots qs
  have entry (q : Q D G ps) := rowName L qs q (total q)
  obtain ⟨name,read⟩ := Classical.axiomOfChoice entry
  let F (q : Q D G ps) : Con L .star :=
    if Universal q then dupTy L else if Empty q then Fan.name L else .var (name q)
  have full (q) (h : Universal q) : F q = dupTy L := ite_eq_left h
  have none (q) (h : Empty q) : F q = Fan.name L := by
    unfold F
    rw [ite_eq_right (fun u => h [] (u [])),ite_eq_left h]
  have fit (q) : (F q).Fits 0 := by
    unfold F
    split
    · exact (Fan.duplicate L 0).fits
    split
    · exact Fan.good _ _
    · exact Nat.le_refl _
  let op (a : X) := row (fun q => F (move q a)) qs
  have step (q) (a : X) : (F q).sub (op a) = F (move q a) := by
    by_cases yes : Universal q
    · rw [full q yes,full _ (show Universal (move q a) from fun t => yes (a :: t))]
      rfl
    by_cases no : Empty q
    · rw [none q no,none _ (show Empty (move q a) from fun t => no (a :: t))]
      rfl
    rw [show F q = .var (name q) by simp only [F,ite_eq_right yes,ite_eq_right no]]
    exact read q _
  have comm (a b : X) (ind : ¬ D.dep a b) : Commute (op a) (op b) := by
    apply rowCommute
    intro q
    rw [step,step,WalkTest.swap q a b ind]
  let S : Action D 0 L :=
    ⟨op,fun a => rowFits _ (fun q => fit (move q a)) qs,comm⟩
  refine ⟨L,S,F,fit,full,none,?_⟩
  intro q w
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change S.run w ((F q).sub (op a)) = _
    rw [step,ih]
    rfl

end TLCA12.Offset.WalkTest
