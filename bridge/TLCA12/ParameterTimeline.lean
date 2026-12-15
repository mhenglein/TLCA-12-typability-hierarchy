import TLCA12.ParameterAdvance

/-! Explicit control on the cost of a repeated right column.
No simplification of the trees is used in these estimates. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {s t : KSub V V} {c e : Nat}

theorem enlarge_price {f : x.Val V} (o : x.fits q c f) (v : Cheap t e) (l : c + 8*q ≤ e) :
    Cheap (x.enlarge f t) e := by
  intro i z
  unfold enlarge
  rw [size_ren]
  exact load_price o v l z

theorem close_collect (x : Bundle) (n : Nat) (f : Nat → x.Val V) :
    (x.table n).close (x.collect n f) = x.collect n (fun i => x.close (f i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    exact pair_eq rfl (ih (fun i => f (i+1)))

theorem located {f : (x.table n).Val V} {g : Nat → x.Val W} {s : KSub V W}
    (e : (x.table n).sub f s = x.collect n g) (l : p ≤ n) :
    x.sub (x.takeAt n f p) s = g p := by
  induction n generalizing p g with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l;exact e
  | succ n ih =>
    have w : (x.sub f.1 s,(x.table n).sub f.2 s) = (g 0,x.collect n (fun i => g (i+1))) := e
    cases p with
    | zero => exact congrArg Prod.fst w
    | succ p => exact ih (g := fun i => g (i+1)) (congrArg Prod.snd w) (by omega)

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
