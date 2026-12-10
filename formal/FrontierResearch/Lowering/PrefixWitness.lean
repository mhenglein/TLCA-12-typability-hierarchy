import FrontierResearch.Lowering.LookupHeads
import FrontierResearch.Lowering.OmegaTrace
import FrontierResearch.Lowering.LocalTrace

/-! Any Fω typing can eliminate its leading quantifiers until its result no
longer converts to a universal. Choose constants returning a fixed closed
arrow, so a substituted variable head cannot expose another quantifier. -/
namespace FrontierResearch.Lowering.PrefixWitness

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys LocalKinding
open FiniteClients (prefixSub prefixSub_map_get instantiate_prefix)

private abbrev arrow := Ty.arr Rigid.unitTy Rigid.unitTy
private theorem arrow_kind : F1.HasKind [] arrow .star :=
  .arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl)))

private def choices (ks : List Kind) : List Ty := ks.map (fun k => LookupHeads.constantAt k arrow)

private theorem tail (xs : List Ty) (j : Nat) : prefixSub xs (xs.length + j) = .var j := by
  induction xs with
  | nil => simp [prefixSub]
  | cons x xs ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem rigid_terminal {d ks : List Kind} (sp : LookupHeads.HeadSpine (ks ++ d) i h .star p) :
    ∀ q b, ¬ Conv (p.subst (prefixSub (choices ks))) (.all q b) := by
  intro q b cv
  by_cases localHead : i < ks.length
  · have slot := sp.lookup
    rw [List.getElem?_append_left localHead, List.getElem?_eq_getElem localHead] at slot
    have arg : prefixSub (choices ks) i = LookupHeads.constantAt h arrow :=
      (prefixSub_map_get _ ks ⟨i,localHead⟩).trans
        (congrArg (fun j => LookupHeads.constantAt j arrow) (Option.some.inj slot))
    have eq := sp.sub_constant_any_proper _ arg arrow_kind
    exact NormalInversion.arrow_not_all (eq.sym.trans cv)
  · have pos : (choices ks).length + (i - ks.length) = i := by simp [choices]; omega
    exact sp.sub_variable_not_all _ (pos ▸ tail (choices ks) (i - ks.length)) cv

private theorem terminal {d ks : List Kind} (p : Ty) (np : BetaNormal p)
    (kp : HasKind (ks ++ d) p .star) (shape : ∀ k b, p ≠ .all k b) :
    ∀ q b, ¬ Conv (p.subst (prefixSub (choices ks))) (.all q b) := by
  rcases LookupHeads.omega_proper_cases np kp with ⟨k,b,eq⟩ | ⟨x,y,rfl⟩ | ⟨i,h,sp⟩
  · exact (shape k b eq).elim
  · exact fun _ _ => NormalInversion.arrow_not_all
  · exact rigid_terminal sp

private theorem consume (p : Ty) (ks : List Kind) (np : BetaNormal p)
    (kp : HasKind (ks ++ d) p .star)
    (src : HasType d g m (p.subst (prefixSub (choices ks)))) :
    ∃ t, HasType d g m t ∧ ∀ q b, ¬ Conv t (.all q b) := by
  induction p generalizing ks with
  | all k b ih =>
    have body : HasType d g m (b.subst (prefixSub (choices (k :: ks)))) := by
      change HasType d g m (b.subst (prefixSub (LookupHeads.constantAt k arrow :: choices ks)))
      rw [← instantiate_prefix]
      exact .inst src (LookupHeads.constantAt_kind k arrow_kind)
    have nb : BetaNormal b := by cases np; assumption
    exact ih (k :: ks) nb (LocalTrace.unAll kp) body
  | _ =>
    exact ⟨_,src,terminal _ np kp (by intro q b eq; cases eq)⟩

/-- The term, context and declaration stay fixed; only type elimination and
conversion occur. The witness cannot convert to any universal, even via a
non-normal intermediate type. -/
theorem expose (src : HasType d g m a) :
    ∃ t, HasType d g m t ∧ ∀ q b, ¬ Conv t (.all q b) := by
  let ka := proper src
  let n := key ka
  have normalized := HasType.conv src n.property.2 (key_kind ka)
  apply consume n.val [] n.property.1 (key_kind ka)
  simpa only [choices, List.map_nil, prefixSub, tyIdentity] using normalized

end FrontierResearch.Lowering.PrefixWitness
