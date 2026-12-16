import TLCA12.ParameterWords

/-! After a first action the entire target image is an expanded
selection tree. Its leaves can be compared using source observations. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

namespace Table
variable (D : Table K n) {u v : Actions K} {s t : KSub K K}

theorem positive_images (a : RankedWord (s::u)) (b : RankedWord (t::v))
    (e : Observe 2 (composed (s::u)) (composed (t::v))) :
    ∀ ⦃i⦄ (x : KVar (ctx n) i), (D.sends (s::u) x).Conv (D.sends (t::v) x) := by
  intro i x
  cases x with
  | old x => cases x
  | top =>
    change ((sat n (D.tree.write (D.fill s))).sub (D.sends u)).Conv
      ((sat n (D.tree.write (D.fill t))).sub (D.sends v))
    rw [sat_sub,sat_sub,Prefix.write_sub,Prefix.write_sub]
    apply sat_conv
    apply Prefix.compare
    intro j x
    have m := LiftSite.bound D.regs.low x
    have y := (characterize_all.mp e x m).test
    exact chain (D.simulate_word a.2 (a.1 x m))
      (chain (move y D.encode) (reverseTest (D.simulate_word b.2 (b.1 x m))))

theorem positive_iff (a : RankedWord (s::u)) (b : RankedWord (t::v)) :
    (∀ A : Ty (ctx n), (A.sub (D.sends (s::u))).Conv (A.sub (D.sends (t::v)))) ↔
    Observe 2 (composed (s::u)) (composed (t::v)) := by
  constructor
  · exact fun h _ o => (D.word_iff o o a b).mp (h _)
  · exact fun e _ => Con.sub_congr _ (D.positive_images a b e)

theorem two (s t : KSub K K) (a : Con K k) :
    a.sub (composed [s,t]) = (a.sub s).sub t := by
  rw [apply_cons,apply_cons,composed,Con.sub_id]

theorem commute_iff (a : KSub.Fits 2 s) (b : KSub.Fits 2 t) :
    Commute (D.send s) (D.send t) ↔
    ∀ A : Ty K, A.Fits 2 → ((A.sub s).sub t).Conv ((A.sub t).sub s) := by
  have i := D.positive_iff (s := s) (u := [t]) (t := t) (v := [s])
    ⟨a,b,trivial⟩ ⟨b,a,trivial⟩
  simpa only [sends,List.map_cons,List.map_nil,two,Observe,Commute] using i

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
