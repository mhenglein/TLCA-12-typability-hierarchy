import TLCA12.ParameterBundle

/-! A strip of length n has register arities n-1 down to zero.
Dropping one layer splits the last bit in every positive arity.
The operation at the end of the strip is a parameter. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def strip (x : Bundle) : Nat → Bundle
  | 0 => x
  | n+1 => .pair (.one n) (strip x n)

theorem strip_nodes (x : Bundle) (n : Nat) :
    (strip x n).nodes = n + x.nodes := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih => rw [strip,Bundle.nodes,Bundle.nodes,ih];omega

abbrev Ground := Bundle.one 0
abbrev Row (n : Nat) := strip Ground n

def fork (d : Bool) (x y : Ty V) : Ty V :=
  if d then .arr x y else .arr y x

theorem fork_sub (d : Bool) (x y : Ty V) (s : KSub V W) :
    (fork d x y).sub s = fork d (x.sub s) (y.sub s) := by cases d <;> rfl

theorem fork_near (d : Bool) {w x y z : Ty V} (u : w.Conv x) (v : y.Conv z) :
    (fork d w y).Conv (fork d x z) := by
  cases d
  · exact .arr v u
  · exact .arr u v

theorem fork_ok (d : Bool) {x y : Ty V} (u : x.Fits 2) (v : y.Fits 2) :
    (fork d x y).Fits 2 := by
  cases d
  · exact ⟨v,u⟩
  · exact ⟨u,v⟩

theorem fork_size (d : Bool) (x y : Ty V) :
    size (fork d x y) = size x + size y + 1 := by
  cases d
  · exact congrArg (·+1) (Nat.add_comm (size y) (size x))
  · rfl

variable {X Y : Bundle}

def finish (e : X.Val V → Y.Val V) : (n : Nat) →
    (strip X n).Val V → (strip Y n).Val V
  | 0, z => e z
  | n+1, z => (z.1,finish e n z.2)

def drop (e : Ty V → X.Val V → Y.Val V) : (n : Nat) →
    (strip X (n+1)).Val V → (strip Y n).Val V
  | 0, z => e z.1 z.2
  | n+1, z => (last n z.1,drop e n z.2)

def peel (d : Bool) (n : Nat) (x : (Row (n+1)).Val V) : (Row n).Val V :=
  drop (X := Ground) (Y := Ground) (fork d) n x

end TLCA12.Offset.Pattern.Parameter.Motion
