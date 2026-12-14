import TLCA12.CrossTestPlain

/-! The same pair of histories can always be read in an ordinary solution.
The endpoints may be replaced by empty words before making the cuts. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Network PairShape.Probe
variable [DecidableEq E]

theorem impossible (atV : Together G p q) : ¬ Unbounded G.d (terms G p q) := by
  let H := Diagram.mk G.slots G.src (fun _ => ([] : List Bool)) (fun _ => [])
  let F := freeLetters Bool
  have eq : live H = live G := by
    funext w h
    induction h generalizing w with
    | nil => rfl
    | cons a h ih => rw [live,live,ih]
  have here (h : List E) : ends F H h [] := by
    induction h with
    | nil => exact ⟨[],.refl _⟩
    | cons a h ih => exact WalkTest.extend.mpr ⟨[],ih,[],.refl _,.refl _⟩
  obtain ⟨v,lp,lq⟩ := atV
  rw [← eq] at lp lq
  intro old
  rw [← unchanged G H.give H.take] at old
  obtain ⟨K,A,sol⟩ := old
  obtain ⟨σ,feed,typed⟩ := plainFeed (G := H) F sol (max p.length q.length) v
  have l := leftRead (feed []) (head p) (Nat.le_max_left ..) lp (here _)
  have x := rightRead (feed []) (head q) (Nat.le_max_right ..) lq (here _)
  obtain ⟨i,main⟩ := typed.finite_order
  rw [pairTest,Cyclic.tripleCut] at main
  obtain ⟨L,Γ,T,z⟩ := Cyclic.lastField main
  rw [meet,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨lp,lq⟩)] at z
  exact Fan.noLoop (Ranked.unrename (fun _ => Γ.length) ((Steps.ap l x).ranked z) (by simp))

theorem separate (fin : FiniteInputs G) (atV : Together G p q) (ne : p ≠ [])
    (no : ¬ Roots D G p q) : Cyclic.Counter D G := by
  classical
  exact ⟨pairTest G p q,clean G ne q,fun _ => accept fin no,impossible atV⟩

end TLCA12.Offset.CrossTest
