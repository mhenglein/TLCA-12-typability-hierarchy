import TLCA12.AperiodicMotion

/-! A finite orbit bounds the first nonzero whenever it exists.
An infinite zero tail needs separate treatment. -/
namespace TLCA12.Offset.Aperiodic.Smart
open Sym

def blank : Str := fun _ => z

theorem expose : blank = push z blank := by
  funext i
  cases i <;> rfl

theorem first (u : Str) : u = blank ∨ ∃ n s y, s ≠ z ∧ u = zeros n (push s y) := by
  by_cases h : ∃ i, u i ≠ z
  · right
    obtain ⟨i,h⟩ := h
    induction i generalizing u with
    | zero =>
      obtain ⟨a,v,rfl⟩ := split u
      exact ⟨0,a,v,h,rfl⟩
    | succ i ih =>
      obtain ⟨a,v,rfl⟩ := split u
      by_cases e : a = z
      · subst a
        obtain ⟨n,s,y,b,rfl⟩ := ih v h
        exact ⟨n+1,s,y,b,rfl⟩
      · exact ⟨0,a,v,e,rfl⟩
  · exact Or.inl (funext fun i => Classical.byContradiction fun e => h ⟨i,e⟩)

theorem zeros_add (n m : Nat) (x : Str) : zeros (n+m) x = zeros n (zeros m x) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact congrArg (push z) ih

theorem zeros_blank (n : Nat) : zeros n blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (push z) ih).trans expose.symm

theorem unique {s a : Sym} {x y : Str} (n m : Nat) (hs : s ≠ z) (ha : a ≠ z)
    (h : zeros n (push s x) = zeros m (push a y)) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (hs (congrFun h 0)).elim
  | succ n ih =>
    cases m with
    | zero => exact (ha (congrFun h.symm 0)).elim
    | succ m => exact congrArg Nat.succ (ih m (funext fun i => congrFun h (i+1)))

def Bound (C : Closed) (B : Nat) :=
  ∀ {n s x y}, s ≠ z → C.P x z (zeros n (push s y)) → n < B

theorem finite_bound (C : Closed) (l : List Str)
    (seen : ∀ x y, C.P x z y → y ∈ l) : ∃ B, Bound C B := by
  suffices ∀ t : List Str, ∃ B, ∀ n s y, s ≠ z → zeros n (push s y) ∈ t → n < B by
    obtain ⟨B,b⟩ := this l
    exact ⟨B,fun h p => b _ _ _ h (seen _ _ p)⟩
  intro t
  induction t with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨B,b⟩ := ih
    by_cases h : ∃ m r u, r ≠ z ∧ a = zeros m (push r u)
    · obtain ⟨m,r,u,hr,rfl⟩ := h
      refine ⟨B+m+1,?_⟩
      intro n s y hs mem
      rcases List.mem_cons.mp mem with eq|mem
      · have := unique n m hs hr eq
        omega
      · have := b n s y hs mem
        omega
    · refine ⟨B,?_⟩
      intro n s y hs mem
      rcases List.mem_cons.mp mem with eq|mem
      · exact (h ⟨n,s,y,hs,eq.symm⟩).elim
      · exact b n s y hs mem

end TLCA12.Offset.Aperiodic.Smart
