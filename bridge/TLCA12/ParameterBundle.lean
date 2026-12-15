import TLCA12.ParameterSaturate

/-! A finite product describes the register arities in one row.
All relations are componentwise. Size bounds here are per component. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

inductive Bundle where
  | one (arity : Nat)
  | pair (left right : Bundle)

abbrev Cell (V : List Kind) := Con V .star
abbrev Col (V : List Kind) (n : Nat) := Con V (Reg n)

namespace Bundle

def nodes : Bundle → Nat
  | .one _ => 1
  | .pair a b => a.nodes + b.nodes

def Val : Bundle → List Kind → Type
  | .one r, V => Col V r
  | .pair x y, V => Val x V × Val y V

def sub : (x : Bundle) → Val x V → KSub V W → Val x W
  | .one _, f, s => f.sub s
  | .pair x y, z, s => (x.sub z.1 s,y.sub z.2 s)

def near : (x : Bundle) → Val x V → Val x V → Prop
  | .one r, f, g => Test (Reg r) f g
  | .pair x y, v, w => x.near v.1 w.1 ∧ y.near v.2 w.2

def fits (h c : Nat) : (x : Bundle) → Val x V → Prop
  | .one r, f => r ≤ h ∧ f.Fits 2 ∧ size f ≤ c
  | .pair x y, z => fits h c x z.1 ∧ fits h c y z.2

variable {x y : Bundle} {f g l : x.Val V} {c d : Nat}

theorem refl (x : Bundle) (f : x.Val V) : x.near f f := by
  induction x with
  | one r => exact fromConv (.refl _)
  | pair x y u v => exact ⟨u _,v _⟩

theorem symm (e : x.near f g) : x.near g f := by
  induction x with
  | one r => exact reverseTest e
  | pair x y u v => exact ⟨u e.1,v e.2⟩

theorem trans (b : x.near f g) (e : x.near g l) : x.near f l := by
  induction x with
  | one r => exact chain b e
  | pair x y u v => exact ⟨u b.1 e.1,v b.2 e.2⟩

theorem stable (e : x.near f g) (r : KSub V W) :
    x.near (x.sub f r) (x.sub g r) := by
  induction x with
  | one _ => exact move e _
  | pair x y u v => exact ⟨u e.1,v e.2⟩

theorem raise (e : x.fits h c f) (p : c ≤ d) : x.fits h d f := by
  induction x with
  | one r => exact ⟨e.1,e.2.1,Nat.le_trans e.2.2 p⟩
  | pair x y u v => exact ⟨u e.1,v e.2⟩

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
