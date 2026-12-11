import FrontierResearch.Lowering.LocalClasses

/-! A reformulation of the collapse question inside Fω. F₁ typability is
equivalent to the existence of a raw Fω derivation of the same subject in
which only the kinds of type instantiations are restricted. -/
namespace FrontierResearch.Lowering.LocalReduction

open Problem5 Problem5.Omega OmegaTrace LocalClasses
open ConversionCore LocalKinding LocalSubstitution

def firstOnly (t : Trace d g m a) : Bool :=
  match t with
  | .var _ _ => true
  | .lam _ v | .gen v | .conv v _ _ => firstOnly v
  | .app f x => firstOnly f && firstOnly x
  | @Trace.inst _ _ _ q _ _ v _ => firstOnly v && F1.firstKind q

private theorem shift_subst_map (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [tySR, tyRS]
    rfl

/-- Proof-level substitution preserves the kinds used by every instantiation. -/
theorem substitute (tr : Trace d g m a) (ok : firstOnly tr = true)
    {s : Nat → Ty} (vs : Valid d e s) :
    (∃ v : Trace e (g.map (Ty.subst s)) m (a.subst s), firstOnly v = true) := by
  induction tr generalizing e s with
  | var here hk => exact ⟨.var (Finite.map_getElem? _ here) (kind_subst hk vs), rfl⟩
  | lam hk body ih =>
    obtain ⟨b,good⟩ := ih ok vs
    exact ⟨.lam (kind_subst hk vs) b,good⟩
  | app f u hf hu =>
    obtain ⟨ofn, fx⟩ := hf (Bool.and_eq_true_iff.mp ok).1 vs
    obtain ⟨arg, ux⟩ := hu (Bool.and_eq_true_iff.mp ok).2 vs
    exact ⟨.app ofn arg,Bool.and_eq_true_iff.mpr ⟨fx,ux⟩⟩
  | @gen k d g m b body ih =>
    have hb := ih ok (LocalSubstitution.lift_valid (q := k) vs)
    rw [shift_subst_map] at hb
    obtain ⟨v, good⟩ := hb
    exact ⟨.gen v,good⟩
  | inst body ha ih =>
    have ⟨f,k⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v, good⟩ := ih f vs
    rw [instSub]
    exact ⟨.inst v (kind_subst ha vs),Bool.and_eq_true_iff.mpr ⟨good,k⟩⟩
  | conv body cv hk ih =>
    obtain ⟨v,good⟩ := ih ok vs
    exact ⟨.conv v (Rigid.raw_sub cv s) (kind_subst hk vs),good⟩

/-- Weaken a first-order-only trace under any kind binder. The typed term stays fixed. -/
theorem under_kind (tr : Trace d g m a) (ok : firstOnly tr = true) (q : Kind) :
    ∃ v : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ), firstOnly v = true := by
  have h := substitute (e := q :: d) (s := fun i => Ty.var (i+1)) tr ok
    (fun {i k} look => HasKind.var (i := i+1) (by simpa using look))
  have same : Ty.subst (fun i => Ty.var (i+1)) = Ty.rename Nat.succ :=
    funext (fun t => ConversionNormal.substVarRename t Nat.succ)
  rw [← same]
  exact h

theorem firstOnly_covered (t : Trace d g m a) (h : firstOnly t = true) : covered t := by
  induction t with
  | var => trivial
  | lam _ _ ih | gen _ ih | conv _ _ _ ih => exact ih h
  | app _ _ ih ix => exact ⟨ih (Bool.and_eq_true_iff.mp h).1, ix (Bool.and_eq_true_iff.mp h).2⟩
  | inst _ _ ih => exact ⟨ih (Bool.and_eq_true_iff.mp h).1, .ordinary (Bool.and_eq_true_iff.mp h).2⟩

/-- Embed a first-order typing as an unrestricted trace with first-order instantiations. -/
theorem embed (h : F1.HasType d g m a) : ∃ t : Trace d g m a, firstOnly t = true := by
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
