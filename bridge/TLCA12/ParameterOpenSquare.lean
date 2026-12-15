import TLCA12.ParameterAssign

/-! Commutation of the extended pair. The component comparisons
suffice because each new image has been abstracted explicitly. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {s t : KSub V V}

def enlarge (x : Bundle) (f : x.Val V) (s : KSub V V) : KSub (x.over V) (x.over V) :=
  fun ⦃_⦄ z => (x.load f s z).ren x.skip

theorem over_sub (x : Bundle) (f : x.Val V) (s : KSub V V) (z : Con V i) :
    ((z.ren x.skip).sub (x.enlarge f s)) = (z.sub s).ren x.skip := by
  rw [Con.ren_sub,Con.sub_ren]
  apply congrArg (fun u : KSub V (x.over V) => z.sub u)
  funext k u
  unfold enlarge load
  rw [prior]

theorem load_square {f g : x.Val V} (e : x.near (x.sub f t) (x.sub g s))
    {u v : KSub W V} (l : ∀ ⦃i⦄ (z : KVar W i), ((u z).sub t).Conv ((v z).sub s)) :
    ∀ ⦃i⦄ (z : KVar (x.over W) i), ((x.load f u z).sub t).Conv ((x.load g v z).sub s) := by
  induction x generalizing W with
  | one n =>
    intro i z
    cases z with
    | top => exact sat_square e
    | old z => exact l z
  | pair x y a b => exact a e.1 (b e.2 l)

theorem enlarge_square {f g : x.Val V} (e : x.near (x.sub f t) (x.sub g s))
    (d : Machine q (imageCost q) s t) :
    ∀ ⦃i⦄ (z : KVar (x.over V) i),
      ((x.enlarge f s z).sub (x.enlarge g t)).Conv
        ((x.enlarge g t z).sub (x.enlarge f s)) := by
  intro i z
  change (((x.load f s z).ren x.skip).sub (x.enlarge g t)).Conv
    (((x.load g t z).ren x.skip).sub (x.enlarge f s))
  rw [over_sub,over_sub,Con.ren_eq_sub,Con.ren_eq_sub]
  exact (load_square e d.square z).sub _

theorem extend {f g : x.Val V} (e : x.near (x.sub f t) (x.sub g s))
    (d : Machine q (imageCost q) s t)
    (u : x.fits q (layer q (reading q (bound q))) f)
    (v : x.fits q (layer q (reading q (bound q))) g) :
    Machine q (imageCost q) (x.enlarge f s) (x.enlarge g t) := by
  refine ⟨over_all u d.low (fun a _ => bank_low a (Nat.zero_le _)),
    over_all u d.header (fun a h => by rw [header_size];omega),?_,?_,?_,enlarge_square e d,
    over_all u d.registers (fun a h => ⟨a,h,rfl⟩)⟩
  · intro i z h;exact (load_ok u d.left z h).ren _
  · intro i z h;exact (load_ok v d.right z h).ren _
  · intro i z
    unfold enlarge
    rw [size_ren,size_ren]
    exact ⟨load_price u (fun ⦃_⦄ z => (d.price z).1) (imageCost_layer _) z,
      load_price v (fun ⦃_⦄ z => (d.price z).2) (imageCost_layer _) z⟩

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
