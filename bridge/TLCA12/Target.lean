import TLCA12.Basic
import FrontierResearch.Lowering.ConversionReflection
import FomegaCollapse.FirstRead
import FomegaCollapse.RankRules

/-! Read order-one judgments into the repository's restricted rules.
Only the kinds actually used by Ranked are bounded. The ambient context
is checked separately when assembling a typability witness. -/
namespace TLCA12

open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FomegaCollapse

private theorem kindOrder_readKind (k : FomegaCollapse.Kind) :
    F1.Boundary.kindOrder (readKind k) = k.order := by
  induction k with
  | star => rfl
  | arr a b iha ihb =>
    simp only [readKind, F1.Boundary.kindOrder, FomegaCollapse.Kind.order, iha, ihb]

private theorem firstKind_readKind {k : FomegaCollapse.Kind} (h : k.order ≤ 1) :
    F1.FirstKind (readKind k) := by
  apply (F1.Boundary.firstKind_iff_order_le_one (readKind k)).mpr
  simpa [kindOrder_readKind] using h

private theorem arrow_bound {j k : FomegaCollapse.Kind}
    (h : (FomegaCollapse.Kind.arr j k).order ≤ 1) : j = .star ∧ F1.FirstKind (readKind k) := by
  have ok := (firstKind_readKind h).ok
  cases j with
  | star => exact ⟨rfl, ⟨ok⟩⟩
  | arr => cases ok

theorem readFits {V : List FomegaCollapse.Kind} {k : FomegaCollapse.Kind}
    {a : FomegaCollapse.Con V k} (h : a.Fits 1) :
    F1.HasKind (V.map readKind) (read a) (readKind k) := by
  induction a with
  | var x =>
    haveI := firstKind_readKind (Con.Fits.order h)
    exact .var (idx_lookup x)
  | ap _ _ ih jh =>
    obtain ⟨rfl, hk⟩ := arrow_bound (Con.Fits.order h.1)
    exact .app (ih h.1) (jh h.2)
  | lam _ ih =>
    obtain ⟨rfl, hk⟩ := arrow_bound h.1
    exact .abs (ih h.2)
  | arr _ _ ih jh => exact .arr (ih h.1) (jh h.2)
  | all j _ ih =>
    haveI := firstKind_readKind (k := j) h.1
    exact .all (ih h.2)

theorem lowerRanked {m : FomegaCollapse.Tm} {V} {Γ : FomegaCollapse.OCtx V} {a}
    (h : FomegaCollapse.Ranked 1 Γ m a) :
    F1.HasType (V.map readKind) (Γ.map read) (readTerm m) (read a) := by
  induction h with
  | var hΓ ha =>
    exact .var (by simp [List.getElem?_map, hΓ]) (readFits ha)
  | ap _ _ ihf ihx =>
    exact .app ihf ihx
  | lam _ ha ih =>
    exact .lam (readFits ha) ih
  | @gen _ Γ _ i _ _ hi ih =>
    letI : F1.FirstKind (readKind i) := firstKind_readKind hi
    rw [readWK Γ i] at ih
    exact .gen ih
  | inst _ _ hb ih =>
    rw [readOpen]
    exact .inst ih (readFits hb)
  | conv ht e hb ih =>
    have ha := readFits (FomegaCollapse.Ranked.fits ht)
    have hb' := readFits hb
    exact .conv ih
      (FrontierResearch.Lowering.ConversionReflection.reflect_conv ha hb'
        (readConv e)) hb'

end TLCA12
