import TLCA12.DecisionCache

/-! Each saturation round can double the magnitude of a finite
entry. Entries that represent multiple shifts store no weight. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
variable {m n : Nat}

namespace Tag

def Bounded (m : Nat) : Tag → Prop
  | .single i => i.natAbs ≤ m
  | _ => True

variable {p q : Tag}

theorem Bounded.up (h : Bounded m p) (a : m ≤ n) : Bounded n p := by
  cases p <;> simp [Bounded] at * <;> omega

theorem Bounded.merge (h : Bounded m p) (g : Bounded m q) : Bounded m (p.merge q) := by
  cases p <;> cases q <;> simp only [Tag.merge] <;> try assumption
  all_goals first | trivial | split <;> first | trivial | assumption

theorem Bounded.neg (h : Bounded m p) : Bounded m p.neg := by
  cases p <;> simp [Bounded,Tag.neg] at * <;> omega

theorem Bounded.plus (h : Bounded m p) (g : Bounded m q) :
    Bounded (m+m) (p.plus q) := by
  cases p <;> cases q <;> simp [Bounded,Tag.plus] at * <;> omega

theorem Bounded.collect {f : V → Tag} {xs : List V} (h : ∀ v, Bounded m (f v)) :
    Bounded m (collect xs f) := by
  induction xs with
  | nil => trivial
  | cons v xs ih => exact (h v).merge ih

end Tag

namespace Input
variable [DecidableEq V] {D : Input V} {T : Tags V}

theorem baseBound (D : Input V) (x y : V) : Tag.Bounded 1 (D.base x y) := by
  apply Tag.Bounded.merge
  · split <;> simp [Tag.Bounded]
  · split <;> simp [Tag.Bounded]

theorem descendBound (D : Input V) (h : ∀ x y, Tag.Bounded m (T x y)) (x y : V) :
    Tag.Bounded m (D.descend T x y) := by
  apply Tag.Bounded.collect
  intro p
  apply Tag.Bounded.collect
  intro q
  unfold projects
  split
  · apply h
  · trivial

theorem nextBound (fin : D.Full) (h : ∀ x y, Tag.Bounded m (T x y)) (p : 0 < m) (x y : V) :
    Tag.Bounded (m+m) (D.round T x y) := by
  rw [round,store.eq fin]
  refine ((h x y).up (by omega)).merge (((D.baseBound x y).up (by omega)).merge
    (((h y x).neg.up (by omega)).merge (((D.descendBound h x y).up (by omega)).merge ?_)))
  apply Tag.Bounded.collect
  exact fun v => (h x v).plus (h v y)

theorem roundBound (fin : D.Full) (n : Nat) (x y : V) :
    Tag.Bounded (2^n) (run D.round n x y) := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    exact nextBound fin ih (Nat.pow_pos (by decide)) x y

theorem linkBound (fin : D.Full) (x y : V) :
    Tag.Bounded (2^(2 * D.vertices.length^2)) (D.links x y) := by
  have size (xs ys : List V) :
      (xs.flatMap fun x => ys.map (fun y => (x,y))).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons _ xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul];omega
  have eq : (grid D.vertices).length = D.vertices.length^2 := by
    rw [grid,size,Nat.pow_two]
  rw [← eq]
  exact roundBound fin _ x y

end Input
end TLCA12.Offset.Pattern.Decision
