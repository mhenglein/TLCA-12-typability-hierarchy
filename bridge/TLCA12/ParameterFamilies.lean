import TLCA12.ParameterReadBack

/-! Use one finite product for the family of low phases. The last
index of a table of depth n is n itself. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {c : Nat}

def table (x : Bundle) : Nat → Bundle
  | 0 => x
  | n+1 => .pair x (table x n)

def collect (x : Bundle) : (n : Nat) → (Nat → x.Val V) → (x.table n).Val V
  | 0, f => f 0
  | n+1, f => (f 0,collect x n (fun i => f (i+1)))

def takeAt (x : Bundle) : (n : Nat) → (x.table n).Val V → Nat → x.Val V
  | 0, f, _ => f
  | _+1, f, 0 => f.1
  | n+1, f, i+1 => takeAt x n f.2 i

theorem table_nodes (x : Bundle) (n : Nat) : (x.table n).nodes = (n+1)*x.nodes := by
  induction n with
  | zero => rw [table,Nat.one_mul]
  | succ n ih => rw [table,nodes,ih,Nat.succ_mul (n+1),Nat.add_comm]

theorem collect_ok {f : Nat → x.Val V} (e : ∀ i ≤ n, x.fits q c (f i)) :
    (x.table n).fits q c (x.collect n f) := by
  induction n generalizing f with
  | zero => exact e _ (Nat.le_refl _)
  | succ n ih => exact ⟨e 0 (Nat.zero_le _),ih (f := fun i => f (i+1))
      (fun i h => e _ (by omega))⟩

theorem take_ok {f : (x.table n).Val V} (e : (x.table n).fits q c f) (p : Nat) :
    x.fits q c (x.takeAt n f p) := by
  induction n generalizing p with
  | zero => exact e
  | succ n ih =>
    cases p
    · exact e.1
    · exact ih e.2 _

theorem collect_sub (x : Bundle) (n : Nat) (f : Nat → x.Val V) (s : KSub V W) :
    (x.table n).sub (x.collect n f) s = x.collect n (fun i => x.sub (f i) s) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact congrArg (fun y => (x.sub (f 0) s,y)) (ih (fun i => f (i+1)))

theorem collect_near {f g : Nat → x.Val V} (e : ∀ i ≤ n, x.near (f i) (g i)) :
    (x.table n).near (x.collect n f) (x.collect n g) := by
  induction n generalizing f g with
  | zero => exact e _ (Nat.le_refl _)
  | succ n ih => exact ⟨e 0 (Nat.zero_le _),ih (f := fun i => f (i+1))
      (g := fun i => g (i+1)) (fun i h => e _ (by omega))⟩

theorem take_collected {f : (x.table n).Val V} {g : Nat → x.Val W} {s : KSub V W}
    (e : (x.table n).near ((x.table n).sub f s) (x.collect n g)) (l : p ≤ n) :
    x.near (x.sub (x.takeAt n f p) s) (g p) := by
  induction n generalizing p g with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l;exact e
  | succ n ih =>
    cases p with
    | zero => exact e.1
    | succ p => exact ih (g := fun i => g (i+1)) e.2 (by omega)

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
