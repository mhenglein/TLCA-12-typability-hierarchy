import TLCA12.RayTestCount

/-! Every vertex admits a height for each letter. These heights need
not be uniformly bounded and do not impose a lower bound on sending words. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X]

def Cost (G : Diagram V E X) (x : X) (h : V → Nat) (v : V) (e : E) :=
  h (G.src e) + (G.take e).count x ≤ h v + (G.give e).count x

def HeightsAt (G : Diagram V E X) (x : X) :=
  ∃ h, ∀ v e, e ∈ G.slots v → Cost G x h v e

theorem needed (ok : Schedulable D G) (x : X) : HeightsAt G x := by
  obtain ⟨d,h⟩ := ok
  refine ⟨fun v => (d v).count x,?_⟩
  intro v e he
  obtain ⟨_,_,a,b⟩ := h v e he
  have m := counts x a
  have q := counts x b
  simp only [List.count_append] at m q
  simp only [Cost]
  omega

theorem letters_le {xs : List X} (sub : ∀ x ∈ s, x ∈ xs) :
    s.length ≤ (xs.map fun x => s.count x).sum := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons z s ih =>
    have grow (l : List X) :
        (l.map fun x => (z::s).count x).sum =
        (l.map fun x => s.count x).sum + l.count z := by
      induction l with
      | nil => simp
      | cons x xs h =>
        simp only [List.map_cons,List.sum_cons,h]
        rw [List.count_cons,List.count_cons (a := z) (b := x) (l := xs)]
        by_cases a : z = x
        · subst z; simp; omega
        · simp [a,Ne.symm a]; omega
    have pos := List.count_pos_iff.mpr (sub z List.mem_cons_self)
    have le := ih (fun x m => sub _ (List.mem_cons_of_mem _ m))
    rw [grow,List.length_cons]
    omega

variable [DecidableEq E]

theorem short {letters : List X} (all : ∀ e, ∀ x ∈ G.take e, x ∈ letters)
    {h : X → V → Nat} (ok : ∀ x v e, e ∈ G.slots v → Cost G x (h x) v e)
    (cap : ∀ e : E, (G.take e).length ≤ n) (run : ends D G p t) (l : live G v p) :
    ∃ s, ends D G p s ∧ (∀ x ∈ s, x ∈ letters) ∧ ∀ x, s.count x ≤ h x v + n := by
  induction p generalizing v t with
  | nil => exact ⟨[],⟨[],.refl _⟩,by simp,by simp⟩
  | cons e p ih =>
    simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
    obtain ⟨m,r,_⟩ := WalkTest.extend.mp run
    obtain ⟨a,f,_,_⟩ := support all r
    obtain ⟨s,rs,_,b⟩ := ih r l.2
    rw [f] at rs
    obtain ⟨y,g,c⟩ := RayTest.residual f run
    obtain ⟨z,k,sub,_⟩ := support all g
    rw [k] at g
    refine ⟨z,by rw [k]; exact ⟨[],by rw [List.append_nil]; exact .refl _⟩,sub,?_⟩
    intro x
    have less := Nat.le_trans (leCount x rs) (b x)
    have sz := Nat.le_trans (List.count_le_length (a := x)) (cap e)
    have w := ok x v e l.1
    unfold Cost at w
    apply Nat.le_trans (leCount x g)
    rw [List.count_append,c]
    omega

end TLCA12.Offset.RayTest
