import TLCA12.AperiodicPeriod

/-! Eliminate stationary transitions of a moving-tape machine.
The pending state memorizes the old controller and the right
neighbour. It always returns to an ordinary state in one step. -/
namespace TLCA12.Offset.Aperiodic
open Scheme Return Fold

variable {V A : Type}

structure Table (V A : Type) where
  move : V → Option Bool
  write : V → A
  next : V → A → V

namespace Table

variable (T : Table V A)

def step (c : Config V A) : Config V A :=
  match T.move c.1 with
  | none => (T.next c.1 (T.write c.1),c.2)
  | some b =>
    (T.next c.1 (c.2 b 0), fun d =>
      if d = b then fun i => c.2 d (i+1) else put (T.write c.1) (c.2 d))

def run (c : Config V A) : Nat → Config V A
  | 0 => c
  | n+1 => run (T.step c) n

def Periodic := ∃ c : Config V A, ∃ n : Nat, T.run c (n+1) = c

abbrev Phase (V A : Type) := Sum V (V × A)

def machine : Machine (Phase V A) A where
  move
    | .inl v => (T.move v).getD true
    | .inr _ => false
  write
    | .inl v => T.write v
    | .inr p => p.2
  next
    | .inl v,a =>
      match T.move v with
      | none => .inr (v,a)
      | some _ => .inl (T.next v a)
    | .inr p,a => .inl (T.next p.1 a)

def lift (c : Config V A) : Config (Phase V A) A := (.inl c.1,c.2)

private theorem lift_inj {c d : Config V A} (h : lift c = lift d) : c = d := by
  simpa [lift,Prod.ext_iff] using h

theorem moving {c : Config V A} {b : Bool} (h : T.move c.1 = some b) :
    T.machine.step (lift c) = lift (T.step c) := by
  simp [machine,lift,step,Machine.step,Machine.read,h]

theorem staying {c : Config V A} (h : T.move c.1 = none) :
    T.machine.step (T.machine.step (lift c)) = lift (T.step c) := by
  apply Prod.ext
  · simp [machine,lift,step,Machine.step,Machine.read,h,put]
  · funext d i
    cases d <;> cases i <;> simp [machine,lift,step,Machine.step,Machine.read,h,put]

theorem stretch (c : Config V A) (n : Nat) :
    ∃ m, n ≤ m ∧ T.machine.run (lift c) m = lift (T.run c n) := by
  induction n generalizing c with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨m,ge,eq⟩ := ih (T.step c)
    cases h : T.move c.1 with
    | some d => exact ⟨m+1,by omega,by rw [Machine.run,T.moving h,eq,run]⟩
    | none => exact ⟨m+2,by omega,by rw [Machine.run,Machine.run,T.staying h,eq,run]⟩

theorem shrink {c d : Config V A} (n : Nat)
    (h : T.machine.run (lift c) n = lift d) :
    ∃ m, (0 < n → 0 < m) ∧ T.run c m = d := by
  match n with
  | 0 => exact ⟨0,by omega,lift_inj h⟩
  | i+1 =>
    suffices ∃ k, T.run (T.step c) k = d by
      obtain ⟨k,eq⟩ := this
      exact ⟨k+1,by omega,eq⟩
    rw [Machine.run] at h
    cases e : T.move c.1 with
    | some b =>
      rw [T.moving e] at h
      obtain ⟨m,_,eq⟩ := shrink i h
      exact ⟨m,eq⟩
    | none =>
      cases i with
      | zero => simp [Machine.run,Machine.step,machine,lift,e] at h
      | succ j =>
        rw [Machine.run,T.staying e] at h
        obtain ⟨m,_,eq⟩ := shrink j h
        exact ⟨m,eq⟩
termination_by n

theorem periodic_iff : T.machine.Periodic ↔ T.Periodic := by
  constructor
  · rintro ⟨⟨v,t⟩,n,h⟩
    have base (c : Config V A) (p : T.machine.run (lift c) (n+1) = lift c) : T.Periodic := by
      obtain ⟨m,pos,r⟩ := T.shrink (n+1) p
      cases m with
      | zero => exact False.elim (by omega)
      | succ m => exact ⟨c,m,r⟩
    cases v with
    | inl v => exact base (v,t) h
    | inr a =>
      have p := congrArg T.machine.step h
      rw [← Machine.advance,Machine.run] at p
      exact base (T.next a.1 (t false 0),(T.machine.step (.inr a,t)).2) p
  · rintro ⟨c,n,h⟩
    obtain ⟨m,le,r⟩ := T.stretch c (n+1)
    rw [h] at r
    cases m with
    | zero => omega
    | succ m => exact ⟨lift c,m,r⟩

theorem tour_iff [DecidableEq A] [DecidableEq V] (ports : List (Phase V A × A))
    (all : ∀ e, e ∈ ports) :
    (∃ w : Tour (T.machine.graph ports),
      Twice (stacks A) (T.machine.graph ports).give (T.machine.graph ports).take w.ports)
    ↔ T.Periodic :=
  (T.machine.tour_iff ports all).trans T.periodic_iff

end Table
end TLCA12.Offset.Aperiodic
