import TLCA12.Source
import TLCA12.Target

/-! Lift local F₁ at its actual order, without first retyping the term. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FomegaCollapse (Con OCtx)

private theorem encodeKind_order (k : Kind) :
    (encodeKind k).order = F1.Boundary.kindOrder k := by
  induction k with
  | star => rfl
  | arr a b iha ihb =>
      simp only [encodeKind, FomegaCollapse.Kind.order, F1.Boundary.kindOrder, iha, ihb]

private theorem encodeKind_fits {k : Kind} [F1.FirstKind k] :
    (encodeKind k).order ≤ 1 := by
  rw [encodeKind_order]
  exact (F1.Boundary.firstKind_iff_order_le_one k).mp (inferInstance : F1.FirstKind k)

theorem representFits {d a k} (h : F1.HasKind d a k) :
    ∃ c : Con (d.map encodeKind) (encodeKind k), read c = a ∧ c.Fits 1 := by
  induction h with
  | var hv =>
    obtain ⟨x, rfl⟩ := lookup hv
    exact ⟨.var x, rfl, encodeKind_fits⟩
  | arr _ _ ih jh =>
    obtain ⟨a, rfl, ha⟩ := ih
    obtain ⟨b, rfl, hb⟩ := jh
    exact ⟨.arr a b, rfl, ha, hb⟩
  | app _ _ ih jh =>
    obtain ⟨f, rfl, hf⟩ := ih
    obtain ⟨x, rfl, hx⟩ := jh
    exact ⟨.ap f x, rfl, hf, hx⟩
  | all _ ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    exact ⟨.all _ b, congrArg (fun k => Ty.all k (read b)) (read_encodeKind _),
      encodeKind_fits, hb⟩
  | @abs j _ _ _ _ ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    exact ⟨.lam b, rfl, encodeKind_fits (k := .arr .star j), hb⟩

private theorem repType {d a} (h : F1.HasKind d a .star) :
    ∃ c : Con (d.map encodeKind) .star, read c = a ∧ c.Fits 1 := representFits h

theorem encodeRanked {d g m a} (h : F1.HasType d g m a)
    (Γ : OCtx (d.map encodeKind)) (e : Γ.map read = g) :
    ∃ c : Con (d.map encodeKind) .star, read c = a ∧ FomegaCollapse.Ranked 1 Γ (encodeTerm m) c := by
  induction h with
  | var hv hk =>
    rw [← e, List.getElem?_map] at hv
    obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨b, hb, hbf⟩ := repType hk
    cases read_injective (he.trans hb.symm)
    exact ⟨c, he, .var hc hbf⟩
  | lam ha _ ih =>
    obtain ⟨b, rfl, hbf⟩ := repType ha
    obtain ⟨c, rfl, hcr⟩ := ih (b :: Γ) (by rw [List.map_cons, e])
    exact ⟨.arr b c, rfl, .lam hcr hbf⟩
  | app _ _ ih jh =>
    obtain ⟨f, ef, hf⟩ := ih Γ e
    obtain ⟨x, ex, hx⟩ := jh Γ e
    cases f <;> simp [read] at ef
    cases read_injective (ef.1.trans ex.symm)
    exact ⟨_, ef.2, .ap hf hx⟩
  | @gen i _ _ _ _ _ _ ih =>
    obtain ⟨b, rfl, hbr⟩ := ih (OCtx.wk Γ (encodeKind i)) (by rw [readWK, e])
    exact ⟨.all (encodeKind i) b, by simp only [read, read_encodeKind],
      .gen hbr encodeKind_fits⟩
  | inst _ ha ih =>
    obtain ⟨f, ef, hf⟩ := ih Γ e
    cases f <;> simp [read] at ef
    obtain ⟨rfl, rfl⟩ := ef
    have arg := representFits ha
    rw [encode_readKind] at arg
    obtain ⟨x, rfl, hxf⟩ := arg
    exact ⟨_, readOpen _ x, .inst x hf hxf⟩
  | conv _ hc hb ih =>
    obtain ⟨b, rfl, hbr⟩ := repType hb
    obtain ⟨c, rfl, hcr⟩ := ih Γ e
    exact ⟨b, rfl, .conv hcr (encodeConv (F1.Embedding.conv_embed hc)) hbr⟩

end TLCA12
