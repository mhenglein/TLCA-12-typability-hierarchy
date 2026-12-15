import TLCA12.ParameterLocalUnit

/-! Two noncommuting actions on two symbols induce commuting actions
on one. Their source discrepancy is visible to a higher-order observer. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

namespace Example

abbrev pair := [Reg 1, Reg 1]
abbrev fst : KVar pair (Reg 1) := .top
abbrev snd : KVar pair (Reg 1) := .old .top

def collapse : KSub pair pair
  | _, .top => .var snd
  | _, .old .top => .var snd
  | _, .old (.old x) => nomatch x

def expandFirst : KSub pair pair
  | _, .top => outer _ (.var fst)
  | _, .old .top => .var snd
  | _, .old (.old x) => nomatch x

theorem regs : Registers pair := by
  intro i h
  simp [pair] at h
  exact ⟨1,h⟩

theorem collapse_ok : KSub.Fits 2 collapse := by
  intro i x l
  cases x with
  | top => exact l
  | old x =>
    cases x with
    | top => exact l
    | old x => cases x

theorem expand_ok : KSub.Fits 2 expandFirst := by
  intro i x l
  cases x with
  | top => exact outer_ok (a := .var fst) l
  | old x =>
    cases x with
    | top => exact l
    | old x => cases x

theorem weak : Observe 2 expandFirst KSub.identity := by
  apply Same.observe
  apply regs.good.same
  intro i x
  cases x with
  | top => exact outer_test (.var fst)
  | old x =>
    cases x with
    | top => exact fromConv (.refl (.var snd))
    | old x => cases x

theorem distinct : ¬ Commute collapse expandFirst := by
  intro h
  have e : Identical (product collapse expandFirst) (product expandFirst collapse) := by
    intro A
    have e := h A
    rw [Con.sub_sub,Con.sub_sub] at e
    exact e
  have v := (LiftSite.probe e fst).symm
  change ((outer _ (Con.var fst)).sub collapse).Conv (.var snd) at v
  rw [outer_sub] at v
  exact Rigid.no_lam (.var snd) _ v

theorem strict : ∃ D : Table pair 2,
    ¬ Commute collapse expandFirst ∧ Commute (D.send collapse) (D.send expandFirst) := by
  obtain ⟨D⟩ := (table_iff (n := 2) regs).mpr (by decide)
  refine ⟨D,distinct,(D.commute_iff collapse_ok expand_ok).mpr ?_⟩
  intro A o
  have l := weak _ (o.sub collapse_ok)
  have r := weak _ o
  rw [Con.sub_id] at l r
  exact l.trans (r.symm.sub collapse)

end Example

end TLCA12.Offset.Pattern.Parameter.Packing
