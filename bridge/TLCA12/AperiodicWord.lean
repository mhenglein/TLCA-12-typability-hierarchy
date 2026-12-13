import TLCA12.LongPathPeriod

/-! Two independent stacks of symbols. On infinite stacks, a prefix
replacement which admits two consecutive applications has a fixed
point. This direction needs no enumeration of the symbol set. -/
namespace TLCA12.Offset.Aperiodic
open Scheme Return

variable {A : Type}

abbrev Letter (A : Type) := Bool × A
abbrev Stream (A : Type) := Nat → A
abbrev Tape (A : Type) := Bool → Stream A

def stacks (A : Type) : Alphabet (Letter A) where
  dep a b := a.1 = b.1
  same _ := rfl
  flip h := h.symm

def side (d : Bool) (u : List (Letter A)) :=
  u.filterMap fun a => if a.1 = d then some a.2 else none

variable {s t u v : List (Letter A)}

theorem same_side (h : Same (stacks A) u v) (d : Bool) : side d u = side d v := by
  induction h with
  | refl => rfl
  | cons _ ih => simp only [side,List.filterMap_cons] at *; rw [ih]
  | @swap a b _ h =>
    change a.1 ≠ b.1 at h
    by_cases i : a.1 = d
    · have j : b.1 ≠ d := fun e => h (i.trans e.symm)
      simp [side,i,j]
    · by_cases j : b.1 = d <;> simp [side,i,j]
  | trans _ _ ih jh => exact ih.trans jh

theorem apart_side (h : Apart (stacks A) u v) (d : Bool) : side d u = [] ∨ side d v = [] := by
  by_cases p : ∃ a ∈ u, a.1 = d
  · obtain ⟨a,ha,rfl⟩ := p
    right
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hb
    have ne : c.1 ≠ a.1 := fun eq => h a ha c hc eq.symm
    simp [ne] at e
  · left
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    obtain ⟨c,hc,e⟩ := List.mem_filterMap.mp hb
    have ne : c.1 ≠ d := fun eq => p ⟨c,hc,eq⟩
    simp [ne] at e

def put (a : A) (x : Stream A) : Stream A
  | 0 => a
  | i+1 => x i

def push (u : List A) (x : Stream A) : Stream A := u.foldr put x

theorem push_append (u v : List A) (x : Stream A) :
    push (u ++ v) x = push u (push v x) := List.foldr_append

private theorem push_at (u : List A) (x : Stream A) (i : Nat) :
    push u x i = if h : i < u.length then u[i] else x (i-u.length) := by
  induction u generalizing i with
  | nil => simp [push]
  | cons a u ih =>
    cases i with
    | zero => simp [push,put]
    | succ i => simpa [push,put] using ih i

private theorem ripple (a : A) (u : List A) : ∃ x : Stream A, push u x = x := by
  by_cases h : 0 < u.length
  · let x : Stream A := fun i => u[i % u.length]'(Nat.mod_lt _ h)
    refine ⟨x,?_⟩
    funext i
    rw [push_at]
    split
    next small => simp [x,Nat.mod_eq_of_lt small]
    next large =>
      have eq : (i-u.length) % u.length = i % u.length := by
        have e := Nat.add_mod_right (i-u.length) u.length
        rw [Nat.sub_add_cancel (Nat.le_of_not_gt large)] at e
        exact e.symm
      simp [x,eq]
  · have emp : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    exact ⟨fun _ => a,rfl⟩

def load (u : List (Letter A)) (w : Tape A) : Tape A := fun d => push (side d u) (w d)

theorem load_same (h : Same (stacks A) u v) (w : Tape A) : load u w = load v w := by
  funext d
  simp only [load,same_side h]

theorem load_append (u v : List (Letter A)) (w : Tape A) :
    load (u ++ v) w = load u (load v w) := by
  funext d
  simp [load,side,push_append]

theorem fixed [DecidableEq A] (a : A) (h : Compatible (stacks A) u v) :
    ∃ w : Tape A, load u w = load v w := by
  obtain ⟨p,x,y,l,r,j⟩ := factor h
  have each : ∀ d, ∃ w : Stream A, push (side d x) w = push (side d y) w := by
    intro d
    rcases apart_side j d with e|e
    · rw [e]; obtain ⟨w,b⟩ := ripple a (side d y); exact ⟨w,b.symm⟩
    · rw [e]; exact ripple a (side d x)
  let w := fun d => Classical.choose (each d)
  refine ⟨w,?_⟩
  rw [load_same l,load_same r,load_append,load_append]
  exact congrArg (load p) (funext fun d => Classical.choose_spec (each d))

end TLCA12.Offset.Aperiodic
