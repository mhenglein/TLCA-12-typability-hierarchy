import TLCA12.ParameterViewsCarry

/-! Account for each component before and after a layer is removed.
The kind lists are charged separately. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {X Y : Bundle} {c r : Nat}

def layer (h c : Nat) := 2*c + 10*h + 13

theorem layer_ge (h c : Nat) : c ≤ layer h c := by unfold layer;omega

theorem finish_price {e : X.Val V → Y.Val V} (inc : c ≤ r)
    (cost : ∀ ⦃z⦄, X.fits h c z → Y.fits h r (e z))
    {x : (strip X a).Val V} (o : (strip X a).fits h c x) :
    (strip Y a).fits h r (finish e a x) := by
  induction a with
  | zero => exact cost o
  | succ a ih => exact ⟨Bundle.raise o.1 inc,ih o.2⟩

theorem drop_price {e : Ty V → X.Val V → Y.Val V}
    (cost : ∀ ⦃z x⦄, Ground.fits h c z → X.fits h c x → Y.fits h (layer h c) (e z x))
    {x : (strip X (a+1)).Val V} (o : (strip X (a+1)).fits h c x) :
    (strip Y a).fits h (layer h c) (drop e a x) := by
  induction a with
  | zero => exact cost o.1 o.2
  | succ a ih =>
    have l : a+1 ≤ h := o.1.1
    have u : size x.1 ≤ c := o.1.2.2
    refine ⟨⟨by omega,last_ok o.1.2.1,?_⟩,ih o.2⟩
    change size (last a x.1) ≤ layer h c
    erw [last_size];unfold layer;omega

theorem delay_price {x : (Live (a+1) n).Val V} (o : (Live (a+1) n).fits h c x) :
    (Live a (n+1)).fits h (layer h c) (delay a n x) := by
  apply drop_price _ o
  intro z y u v
  exact ⟨Bundle.raise u (layer_ge h c),Bundle.raise v (layer_ge h c)⟩

theorem peel_price (d : Bool) {x : (Row (a+1)).Val V} (o : (Row (a+1)).fits h c x) :
    (Row a).fits h (layer h c) (peel d a x) := by
  apply drop_price _ o
  intro z y u v
  refine ⟨Nat.zero_le _,fork_ok d u.2.1 v.2.1,?_⟩
  change size (fork d z y) ≤ _
  have l : size z ≤ c := u.2.2
  have k : size y ≤ c := v.2.2
  apply Nat.le_trans (Nat.le_of_eq (fork_size d z y))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add l k) 1) (by unfold layer;omega)

end TLCA12.Offset.Pattern.Parameter.Motion
