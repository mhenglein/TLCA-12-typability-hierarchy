import TLCA12.PairSplitPorts

/-! Finite families can synchronize their starting times by taking a
maximum. They can synchronize positive advances by taking a product. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

variable {d k : Nat}

theorem Jump.multiple (h : Jump r s P P n d) (hs : KSub.Fits r s) (pos : 0 < k) :
    Jump r s P P n (d*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k = 0
    · simpa [z] using h
    have last := h.shift hs (Nat.le_add_right n (d*k))
    unfold Jump
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact changeInput (ih (by omega)) last

def Advances (r : Nat) (s : KSub K K) (P : Con K .star) :=
  ∃ n d, 0 < d ∧ Jump r s P P n d

theorem common (hs : KSub.Fits r s) (xs : List (Con K .star))
    (localStep : ∀ P ∈ xs, Advances r s P) :
    ∃ n d, 0 < d ∧ ∀ P ∈ xs, Jump r s P P n d := by
  induction xs with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons P xs ih =>
    obtain ⟨a,b,hb,u⟩ := localStep P List.mem_cons_self
    obtain ⟨l,m,hm,v⟩ := ih (fun _ h => localStep _ (List.mem_cons_of_mem _ h))
    refine ⟨max a l,b*m,Nat.mul_pos hb hm,?_⟩
    intro Q h
    rcases List.mem_cons.mp h with rfl|h
    · exact (u.multiple hs hm).shift hs (Nat.le_max_left _ _)
    · rw [Nat.mul_comm]
      exact ((v _ h).multiple hs hb).shift hs (Nat.le_max_right _ _)

private theorem latest (hs : KSub.Fits r s) (xs : List E)
    (a : ∀ e, ∃ n, Link G r s t A B e n d) :
    ∃ n, ∀ e ∈ xs, Link G r s t A B e n d := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons e xs ih =>
    obtain ⟨i,h⟩ := a e
    obtain ⟨j,u⟩ := ih
    refine ⟨max i j,?_⟩
    intro f he
    rcases List.mem_cons.mp he with rfl|m
    · exact Jump.shift h hs (Nat.le_max_left _ _)
    · exact Jump.shift (u _ m) hs (Nat.le_max_right _ _)

theorem missing (g : Common G p r s t A B) (c : Commute s t)
    (fin : FiniteGraph V ∨ FiniteGraph E) (no : ¬ One G p r) (pos : 0 < d) :
    ∃ e, ∀ n, ¬ Link G r s t A B e n d := by
  obtain ⟨xs,f,all,src,g'⟩ := restrictPorts g fin
  apply Classical.byContradiction
  intro fail
  have a (e) : ∃ n, Link G r s t A B e n d := by
    apply Classical.byContradiction
    intro b
    exact fail ⟨e,fun n h => b ⟨n,h⟩⟩
  obtain ⟨n,h⟩ := latest g.first xs a
  apply no
  apply PairSplit.one g' c (n := n) pos
  intro e
  have u := h (f e) (all e)
  unfold Link at u
  rw [src] at u
  exact u

end TLCA12.Offset.PairSplit
