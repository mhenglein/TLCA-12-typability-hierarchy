import TLCA12.PatternSolution

/-! The user specifies only pairs of arrow patterns. Hole names are
shared across the list, and the set of possible names can be infinite. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}

inductive Form (X : Type)
  | hole : X → Form X
  | arr : Form X → Form X → Form X

abbrev Pairs (X : Type) := List (Form X × Form X)

namespace Form

def read (f : X → Ty K) : Form X → Ty K
  | .hole x => f x
  | .arr a b => .arr (a.read f) (b.read f)

theorem read.ok {r : Nat} {f : X → Ty K} (h : ∀ v, (f v).Fits r) (a : Form X) :
    (a.read f).Fits r := by
  induction a with
  | hole x => exact h _
  | arr _ _ i j => exact ⟨i,j⟩

def parts : Form X → List (Form X)
  | .hole x => [.hole x]
  | .arr a b => .arr a b :: a.parts ++ b.parts

theorem mem (a : Form X) : a ∈ a.parts := by
  cases a <;> simp [parts]

theorem children {a b c : Form X} (h : arr a b ∈ c.parts) :
    a ∈ c.parts ∧ b ∈ c.parts := by
  induction c with
  | hole x => simp [parts] at h
  | arr u v i j =>
    simp only [parts,List.mem_append,List.mem_cons] at h ⊢
    rcases h with (e|l)|r
    · cases e
      exact ⟨.inl (.inr (mem _)),.inr (mem _)⟩
    · exact ⟨.inl (.inr (i l).1),.inl (.inr (i l).2)⟩
    · exact ⟨.inr (j r).1,.inr (j r).2⟩

end Form

namespace Pairs

def Solvable (ps : Pairs X) (r : Nat) :=
  ∃ (K : List Kind) (f : X → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ x, (f x).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧
    ∀ a b, (a,b) ∈ ps → ((a.read f).sub s).Conv ((b.read f).sub t)

def nodes (ps : Pairs X) := ps.flatMap (fun q => q.1.parts ++ q.2.parts)

abbrev Vertex (ps : Pairs X) := {v // v ∈ ps.nodes}

def graph (ps : Pairs X) : Graph ps.Vertex where
  fork x a b := x.val = .arr a.val b.val
  ask x y := (x.val,y.val) ∈ ps

end Pairs
end TLCA12.Offset.Pattern
