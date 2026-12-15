import TLCA12.ParameterStart

/-! A list of fresh parameters with a prescribed product of arities.
New entries are prepended to an existing context. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle

def over : Bundle → List Kind → List Kind
  | .one n, V => Reg n :: V
  | .pair x y, V => x.over (y.over V)

theorem length (x : Bundle) (V : List Kind) : (x.over V).length = x.nodes + V.length := by
  induction x generalizing V with
  | one n => rw [over,List.length_cons,nodes,Nat.add_comm]
  | pair x y u v => rw [over,u,v,nodes,Nat.add_assoc]

def skip : (x : Bundle) → {V : List Kind} → KRen V (x.over V)
  | .one _, _, _, z => .old z
  | .pair x y, _, _, z => x.skip (y.skip z)

def assign : (x : Bundle) → {V : List Kind} → Val x W → KSub V W → KSub (x.over V) W
  | .one _, _, f, _, _, .top => f
  | .one _, _, _, s, _, .old z => s z
  | .pair x y, _, f, s, _, z => x.assign f.1 (y.assign f.2 s) z

theorem prior (x : Bundle) (f : x.Val W) (s : KSub V W) (z : KVar V i) :
    x.assign f s (x.skip z) = s z := by
  induction x generalizing V with
  | one => rfl
  | pair x y u v =>
    change x.assign f.1 (y.assign f.2 s) (x.skip (y.skip z)) = _
    rw [u,v]

theorem prior_sub (x : Bundle) (f : x.Val W) (s : KSub V W) (g : Con V i) :
    (g.sub (KRen.toSub x.skip)).sub (x.assign f s) = g.sub s := by
  rw [← Con.ren_eq_sub,Con.ren_sub]
  apply congrArg (fun t : KSub V W => g.sub t)
  funext k z
  exact prior x f s z

def vars : (x : Bundle) → (V : List Kind) → x.Val (x.over V)
  | .one _, _ => .var .top
  | .pair x y, V => (x.vars (y.over V),y.sub (y.vars V) (KRen.toSub x.skip))

theorem prior_vals (x y : Bundle) (f : x.Val W) (s : KSub V W) (g : y.Val V) :
    y.sub (y.sub g (KRen.toSub x.skip)) (x.assign f s) = y.sub g s := by
  induction y with
  | one => exact prior_sub _ _ _ _
  | pair a b u v => exact pair_eq (u _) (v _)

theorem lookup (x : Bundle) (f : x.Val W) (s : KSub V W) :
    x.sub (x.vars V) (x.assign f s) = f := by
  induction x generalizing V with
  | one => rfl
  | pair x y u v =>
    exact pair_eq (u f.1 (y.assign f.2 s))
      ((prior_vals x y _ _ _).trans (v f.2 s))

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
