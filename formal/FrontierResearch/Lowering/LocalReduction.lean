import FrontierResearch.Lowering.LocalClasses

/-! A reformulation of the collapse question inside Fω. F₁ typability is
equivalent to the existence of a raw Fω derivation of the same subject in
which only the kinds of type instantiations are restricted. -/
namespace FrontierResearch.Lowering.LocalReduction

open Problem5 Problem5.Omega OmegaTrace LocalClasses

def firstOnly (t : Trace d g m a) : Bool :=
  match t with
  | .var _ _ => true
  | .lam _ v | .gen v | .conv v _ _ => firstOnly v
  | .app f x => firstOnly f && firstOnly x
  | @Trace.inst _ _ _ q _ _ v _ => firstOnly v && F1.firstKind q

theorem firstOnly_covered (t : Trace d g m a) (h : firstOnly t = true) : covered t := by
  induction t with
  | var => trivial
  | lam _ _ ih | gen _ ih | conv _ _ _ ih => exact ih h
  | app _ _ ih ix => exact ⟨ih (Bool.and_eq_true_iff.mp h).1, ix (Bool.and_eq_true_iff.mp h).2⟩
  | inst _ _ ih => exact ⟨ih (Bool.and_eq_true_iff.mp h).1, .ordinary (Bool.and_eq_true_iff.mp h).2⟩

private theorem embed (h : F1.HasType d g m a) : ∃ t : Trace d g m a, firstOnly t = true := by
  induction h with
  | var look hk => exact ⟨.var look (F1.Embedding.hasKind_embed hk), rfl⟩
  | lam hk _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.lam (F1.Embedding.hasKind_embed hk) t, ht⟩
  | app _ _ ih ix =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ix
    exact ⟨.app f x, Bool.and_eq_true_iff.mpr ⟨hf, hx⟩⟩
  | gen _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.gen t, ht⟩
  | inst _ ha ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.inst t (F1.Embedding.hasKind_embed ha), Bool.and_eq_true_iff.mpr ⟨ht, (F1.hasKind_first ha).ok⟩⟩
  | conv _ eq hk ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.conv t (F1.Embedding.conv_embed eq) (F1.Embedding.hasKind_embed hk), ht⟩

/-- The kind context, term declarations, intermediate types, quantifier
introductions, and constructor conversions are all unrestricted Fω data. -/
def OrdinaryProof (m : Term) : Prop :=
  ∃ (d : List Kind) (g : List Ty) (a : Ty), (∀ x ∈ g, HasKind d x .star) ∧
    ∃ t : Trace d g m a, firstOnly t = true

theorem typable_iff_ordinary_proof (m : Term) : F1.Typable m ↔ OrdinaryProof m := by
  constructor
  · rintro ⟨d, g, a, _, wf, ht⟩
    exact ⟨d, g, a, fun x hx => F1.Embedding.hasKind_embed (wf x hx), embed ht⟩
  · rintro ⟨d, g, a, wf, t, h⟩
    exact covered_typable t (firstOnly_covered t h) wf

theorem collapse_iff :
    (∀ m, Omega.Typable m → F1.Typable m) ↔ (∀ m, Omega.Typable m → OrdinaryProof m) :=
  ⟨fun h m hm => (typable_iff_ordinary_proof m).mp (h m hm),
   fun h m hm => (typable_iff_ordinary_proof m).mpr (h m hm)⟩

end FrontierResearch.Lowering.LocalReduction
