import TLCA12.DecisionPivot

/-! The only link information we need per ordered pair. A greatest
entry records more than one shift, not all integer shifts. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

inductive Tag where
  | absent
  | single : Int → Tag
  | many
  deriving DecidableEq, Repr

namespace Tag

def rank : Tag → Nat
  | .absent => 0
  | .single _ => 1
  | .many => 2

def allows : Tag → Int → Prop
  | .absent, _ => False
  | .single a, i => i = a
  | .many, _ => True

def merge : Tag → Tag → Tag
  | .absent, t | t, .absent => t
  | .single i, .single j => if i = j then .single i else .many
  | _, _ => .many

def neg : Tag → Tag
  | .absent => .absent
  | .single i => .single (-i)
  | .many => .many

def plus : Tag → Tag → Tag
  | .absent, _ | _, .absent => .absent
  | .single i, .single j => .single (i+j)
  | _, _ => .many

variable {p q r : Tag}

theorem rank.le (p : Tag) : p.rank ≤ 2 := by cases p <;> simp [rank]

theorem rank.merge (p q : Tag) : p.rank ≤ (p.merge q).rank := by
  cases p <;> cases q <;> simp [Tag.merge,rank]
  rename_i a b
  by_cases h : a = b <;> simp [h]

theorem rank.equal {p q : Tag} (h : (p.merge q).rank = p.rank) : p.merge q = p := by
  cases p <;> cases q <;> simp [Tag.merge,rank] at *
  rename_i a b
  by_cases e : a = b <;> simp [e] at *

theorem left (h : p.allows i) (q : Tag) : (p.merge q).allows i := by
  cases p <;> cases q <;> simp [merge,allows] at *
  all_goals try assumption
  rename_i a b
  by_cases e : a = b <;> simp_all

theorem right (p : Tag) (h : q.allows i) : (p.merge q).allows i := by
  cases p <;> cases q <;> simp [merge,allows] at *
  all_goals try assumption
  rename_i a b
  by_cases e : a = b <;> simp_all

theorem rev (h : p.allows i) : p.neg.allows (-i) := by
  cases p <;> simp_all [allows,neg]

theorem add (h : p.allows i) (g : q.allows j) : (p.plus q).allows (i+j) := by
  cases p <;> cases q <;> simp_all [allows,plus]

def collect (xs : List V) (f : V → Tag) := xs.foldr (fun v r => (f v).merge r) .absent

theorem found {xs : List V} {f : V → Tag} (e : v ∈ xs) (h : (f v).allows i) :
    (collect xs f).allows i := by
  induction xs with
  | nil => cases e
  | cons x xs ih =>
    rcases List.mem_cons.mp e with rfl|e
    · exact left h _
    · exact right _ (ih e)

end Tag
end TLCA12.Offset.Pattern.Decision
