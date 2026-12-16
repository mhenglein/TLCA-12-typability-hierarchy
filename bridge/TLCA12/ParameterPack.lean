import TLCA12.ParameterLayout
import TLCA12.LiftSiteProbe

/-! One encoding serves every endosubstitution of a common context.
Encoding respects an action on all first-order syntax, pointwise at
function kinds. Commuting actions yield genuinely commuting encodings. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W K : List Kind} {i j : Kind} {n : Nat}

abbrev Packed (K : List Kind) (n : Nat) := [header K n]

theorem packed_bound (K : List Kind) (n : Nat) : Bounded 2 (Packed K n) := by
  intro k h
  obtain rfl := List.mem_singleton.mp h
  exact header_low K n

namespace Layout
variable (D : Layout K n) {s t : KSub K K}

noncomputable def encode : KSub K (Packed K n) :=
  fun ⦃_⦄ x => D.read x (.var .top)

noncomputable def send (s : KSub K K) : KSub (Packed K n) (Packed K n)
  | _, .top => D.write (fun ⦃_⦄ x => (s x).sub D.encode)
  | _, .old x => nomatch x

theorem encode_ok : KSub.Fits 2 D.encode :=
  fun ⦃_⦄ x _ => D.read_ok x (header_low K n)

theorem send_ok (h : KSub.Fits 1 s) : KSub.Fits 2 (D.send s) := by
  intro i x _
  cases x with
  | top =>
    apply D.write_ok
    intro j y
    exact ((h y (LiftSite.bound D.low y)).mono (by decide)).sub D.encode_ok
  | old x => cases x

theorem simulate (s : KSub K K) {a : Con K i} (ha : a.Fits 1) :
    Test i ((a.sub D.encode).sub (D.send s)) ((a.sub s).sub D.encode) := by
  rw [Con.sub_sub,Con.sub_sub]
  apply properSub ha
  intro j x _
  dsimp only [encode]
  rw [D.read_sub]
  exact D.project x (fun ⦃_⦄ z => (s z).sub D.encode)

/-- Equality on all proper source types sees every constructor image
through a locally bound neutral head. The target selector is unrestricted. -/
theorem commutes (fs : KSub.Fits 1 s) (ft : KSub.Fits 1 t) (c : Commute s t) :
    Commute (D.send s) (D.send t) := by
  have eq : ∀ ⦃j⦄ (x : KVar K j), ((s x).sub t).Conv ((t x).sub s) := by
    intro j
    apply LiftSite.probe (s := fun ⦃_⦄ x => (s x).sub t) (t := fun ⦃_⦄ x => (t x).sub s)
    intro A
    simpa only [Con.sub_sub] using c A
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro k y
  cases y with
  | old y => cases y
  | top =>
    simp only [send]
    rw [D.write_sub,D.write_sub]
    apply D.compare
    intro j x
    have b := LiftSite.bound D.low x
    exact chain (D.simulate t (fs x b))
      (chain (fromConv ((eq x).sub D.encode)) (reverseTest (D.simulate s (ft x b))))

end Layout

end TLCA12.Offset.Pattern.Parameter
