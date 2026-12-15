import TLCA12.DecisionTag

/-! Iteration stabilizes after two possible increases per entry.
The enumeration need not be irredundant. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

abbrev Tags (V : Type) := V → V → Tag

def grid (xs : List V) := xs.flatMap fun x => xs.map (fun y => (x,y))

theorem grid.mem {xs : List V} (fin : ∀ v, v ∈ xs) (x y : V) : (x,y) ∈ grid xs :=
  List.mem_flatMap.mpr ⟨x,fin _,List.mem_map.mpr ⟨y,fin _,rfl⟩⟩

def size (xs : List (V × V)) (T : Tags V) :=
  (xs.map fun z => (T z.1 z.2).rank).sum

def extend (T U : Tags V) : Tags V := fun x y => (T x y).merge (U x y)

theorem size.bound (xs : List (V × V)) (T : Tags V) : size xs T ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [size]
  | cons z xs ih =>
    rw [size,List.map_cons,List.sum_cons,List.length_cons]
    unfold size at ih
    have := Tag.rank.le (T z.1 z.2)
    omega

theorem size.gain (xs : List (V × V)) (T U : Tags V) :
    size xs T ≤ size xs (extend T U) ∧
    (size xs T = size xs (extend T U) → ∀ z ∈ xs, extend T U z.1 z.2 = T z.1 z.2) := by
  induction xs with
  | nil => simp [size]
  | cons a xs ih =>
    have j : (T a.1 a.2).rank ≤ (extend T U a.1 a.2).rank := Tag.rank.merge _ _
    change ((T a.1 a.2).rank + size xs T ≤ (extend T U a.1 a.2).rank + size xs (extend T U)) ∧
      ((T a.1 a.2).rank + size xs T = (extend T U a.1 a.2).rank + size xs (extend T U) → _)
    refine ⟨by omega,?_⟩
    intro h z e
    rcases List.mem_cons.mp e with rfl|q
    · exact Tag.rank.equal (q := U z.1 z.2)
        (show (extend T U z.1 z.2).rank = (T z.1 z.2).rank by omega)
    · exact ih.2 (by omega) z q

def run (step : Tags V → Tags V) : Nat → Tags V
  | 0 => fun _ _ => .absent
  | n+1 => step (run step n)

variable {step : Tags V → Tags V} {xs : List V}

theorem unstable (fin : ∀ v, v ∈ xs)
    (more : ∀ T, ∃ U, step T = extend T U) {n : Nat}
    (ne : step (run step n) ≠ run step n) :
    n < size (grid xs) (step (run step n)) := by
  have strict (T : Tags V) (h : step T ≠ T) : size (grid xs) T < size (grid xs) (step T) := by
    obtain ⟨U,u⟩ := more T
    rw [u]
    obtain ⟨a,b⟩ := size.gain (grid xs) T U
    exact Nat.lt_of_le_of_ne a (fun e => h (u.trans (funext fun x => funext fun y =>
      b e _ (grid.mem fin x y))))
  induction n with
  | zero => have := strict _ ne;omega
  | succ n ih =>
    have prev : step (run step n) ≠ run step n := by
      intro h
      exact ne (congrArg step h)
    exact Nat.lt_of_le_of_lt (ih prev) (strict _ ne)

theorem stable (fin : ∀ v, v ∈ xs) (more : ∀ T, ∃ U, step T = extend T U) :
    step (run step (2 * (grid xs).length)) = run step (2 * (grid xs).length) := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_le (size.bound _ _) (unstable fin more ne)

end TLCA12.Offset.Pattern.Decision
