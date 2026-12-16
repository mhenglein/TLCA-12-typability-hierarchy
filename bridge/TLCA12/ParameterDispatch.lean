import TLCA12.ParameterPrefix

/-! Build the binary selector tree from arbitrary images. Agreement
at the leaves suffices for agreement on open arguments. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

theorem choice_sub (f g : Col V n) (s : KSub V W) :
    (Compact.select f g).sub s = Compact.select (f.sub s) (g.sub s) := by
  simp only [Compact.select,Con.sub,pairSub,Con.sub_wk,KSub.lift]
  rfl

theorem choice_ok {f g : Col V n} (u : f.Fits 2) (v : g.Fits 2) :
    (Compact.select f g).Fits 2 :=
  ⟨bank_low (n+1) (Nat.zero_le _),point_ok (show Flag.order ≤ 2 by decide)
    (u.ren _) (v.ren _)⟩

theorem choice_conv {a b c d : Col V n} (u : Test _ a c) (v : Test _ b d) :
    (Compact.select a b).Conv (Compact.select c d) :=
  .lam (point_conv _ (testWeaken u Flag) (testWeaken v Flag))

namespace Prefix

def write : {n : Nat} → Prefix K n → KSub K V → Col V n
  | n, .vacant _, _ => blank V (Reg n)
  | _, .leaf x, s => s x
  | _, .join l r, s => Compact.select (l.write s) (r.write s)

theorem write_ok (D : Prefix K n) {s : KSub K V}
    (o : KSub.Fits 2 s) : (D.write s).Fits 2 := by
  induction D with
  | vacant a => exact blank_ok V (bank_low a (Nat.zero_le _))
  | @leaf a x => exact o x (bank_low a (Nat.zero_le _))
  | join _ _ u v => exact choice_ok u v

theorem write_sub (D : Prefix K n) (s : KSub K V) (u : KSub V W) :
    (D.write s).sub u = D.write (fun ⦃_⦄ x => (s x).sub u) := by
  induction D with
  | vacant => exact blank_sub _ _
  | leaf => rfl
  | join l r a b => rw [write,write,choice_sub,a,b]

theorem compare (D : Prefix K n) {s t : KSub K V}
    (u : Pointwise s t) : Test _ (D.write s) (D.write t) := by
  induction D with
  | vacant => exact fromConv (.refl _)
  | leaf x => exact u x
  | join _ _ a b => exact fromConv (choice_conv a b)

end Prefix

end TLCA12.Offset.Pattern.Parameter.Packing
