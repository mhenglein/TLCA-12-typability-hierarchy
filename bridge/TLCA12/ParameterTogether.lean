import TLCA12.ParameterSingleCosts

/-! The same polynomial witness has just one binary parameter. The
order-two solution keeps the two actions and allows two extra selector inputs. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

theorem seed :
    ∃ f : Nat → Ty (ctx 1),
      Machine 1 31 (tick 1) KSub.identity ∧ (∀ i, Light (56*(1+1)^2) (f i)) ∧
      Pairs.Holds f (tick 1) KSub.identity (lhs 1) (rhs 1) := by
  have g : Machine 1 31 (tick 1) KSub.identity := by
    apply at_one (T := KSub.identity) (tick_ok 1) (fun ⦃_⦄ _ l => l)
    · intro i x
      cases x with
      | old y => cases y
      | top =>
        change size (carry 1 (reg 1)) ≤ _
        rw [tick_size]
        exact Nat.le_refl _
    · intro i x;exact show 1 ≤ 31 by decide
    · intro i x
      rw [Con.sub_id]
      exact .refl _
  refine ⟨Compact.code 1,g,?_,Compact.correct 1⟩
  intro i
  rw [Compact.code,Compact.fill]
  split
  · exact ⟨part_ok (reg_ok 1) (Nat.le_refl _) true,by decide⟩
  · exact ⟨part_ok (reg_ok 1) (Nat.le_refl _) false,by change 7+1 ≤ 56*(1+1)^2;decide⟩

theorem first : Within 1 (ctx (1+2)) (2^23*(1+1)^10) := by
  obtain ⟨f,g,l,v⟩ := seed
  exact priced g (by decide) (by decide) (by decide) l v

theorem together (hn : 0 < n) :
    Within n (ctx (n+2)) (2^23*(n+1)^10) := by
  by_cases v : 2 ≤ n
  · obtain ⟨h,m,u,p,e,y⟩ := divide v
    obtain ⟨K,s,t,f,l,z,d,o,a,_⟩ := construction u
    rw [e] at a z
    have j : h+1+1 ≤ n := by omega
    exact priced d (Nat.le_trans l (Motion.width (by omega) p)) z (costs j)
      (fun i => (o i).raise (fill_price j p)) a
  · obtain rfl : n = 1 := by omega
    exact first

end TLCA12.Offset.Pattern.Parameter.Packing
