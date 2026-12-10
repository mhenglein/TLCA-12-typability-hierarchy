import FrontierResearch.Lowering.UnaryRigidity
import FrontierResearch.Lowering.LookupHeads

/-! Extract a subtree found under constructor binders into the original kind context. -/
namespace FrontierResearch.Lowering.ScopeProbe
open Problem5 Problem5.Omega ConversionCore FiniteClients

private def filler (k : Kind) := LookupHeads.constantAt k Rigid.unitTy

private theorem filler_kind (k : Kind) : HasKind ctx (filler k) k :=
  LookupHeads.constantAt_kind k (show F1.HasKind [] Rigid.unitTy .star from
    .all (.arr (.var rfl) (.var rfl)))

/-- Close the locally bound variables with a closed term of their own kind. -/
def strip : List Kind → Nat → Ty
  | [], i => .var i
  | k :: _, 0 => filler k
  | _ :: ks, i + 1 => strip ks i

abbrev sample (ks : List Kind) (t : Ty) := liftSubN ks.length (oneSub t)

private theorem strip_valid (ks : List Kind) : LocalSubstitution.Valid (ks ++ ctx) ctx (strip ks) := by
  induction ks with
  | nil => exact fun h => .var h
  | cons k ks ih =>
    intro i j eq
    cases i with
    | zero => exact (Option.some.inj eq : k = j) ▸ filler_kind k
    | succ i => exact ih eq

private theorem shift_strip (z : Ty) (k : Kind) (ks : List Kind) :
    (z.rename Nat.succ).subst (strip (k :: ks)) = z.subst (strip ks) :=
  tySR z Nat.succ _

private theorem strip_sample (ks : List Kind) (i : Nat) (z : Ty) :
    instantiate (strip ks i) z = ((sample ks z) i).subst (strip ks) := by
  induction ks generalizing i with
  | nil => exact (tyIdentity (oneSub z i)).symm
  | cons k ks ih =>
    cases i with
    | zero => exact Shared.closed_omega_sub (filler_kind (ctx := []) k) _
    | succ i => exact (ih i).trans (shift_strip _ k ks).symm

theorem instantiate_stripped (ks : List Kind) (p t : Ty) :
    instantiate (p.subst (strip ks)) t = (p.subst (sample ks t)).subst (strip ks) := by
  unfold instantiate
  rw [tySS, tySS]
  exact congrArg (fun s => p.subst s) (funext (fun i => strip_sample ks i t))

/-- When a variable changes between the observations, closing its surrounding
binders recovers the two original inputs verbatim. -/
theorem changed (ks : List Kind) {i : Nat} {a b : Ty}
    (different : sample ks a i ≠ sample ks b i) :
    (sample ks a i).subst (strip ks) = a ∧ (sample ks b i).subst (strip ks) = b := by
  induction ks generalizing i with
  | nil =>
    cases i with
    | zero => exact ⟨tyIdentity a,tyIdentity b⟩
    | succ i => exact (different rfl).elim
  | cons k ks ih =>
    cases i with
    | zero => exact (different rfl).elim
    | succ i =>
      have varies : sample ks a i ≠ sample ks b i :=
        fun eq => different (congrArg (Ty.rename Nat.succ) eq)
      obtain ⟨l,r⟩ := ih varies
      exact ⟨(shift_strip _ k ks).trans l,(shift_strip _ k ks).trans r⟩

/-- If the variable at a changing position matches an opposite subtree twice,
the whole subtree supplies a kind-correct factor in the original context.
The subtree may have been reached inside a type abstraction or a universal. -/
theorem extract (ks : List Kind) {i : Nat} {a b c e q : Ty}
    (hq : HasKind (ks ++ .star :: ctx) q j) (ha : HasKind ctx a .star) (hc : HasKind ctx c .star)
    (first : sample ks a i = q.subst (sample ks c))
    (second : sample ks b i = q.subst (sample ks e))
    (different : sample ks a i ≠ sample ks b i) :
    ∃ body, HasKind (.star :: ctx) body .star ∧ instantiate body c = a ∧ instantiate body e = b := by
  obtain ⟨l,r⟩ := changed ks different
  have atC := (instantiate_stripped ks q c).trans ((congrArg (Ty.subst (strip ks)) first.symm).trans l)
  have atE := (instantiate_stripped ks q e).trans ((congrArg (Ty.subst (strip ks)) second.symm).trans r)
  have kb := LocalKinding.kind_subst hq (strip_valid ks)
  have kj := LocalKinding.kind_inst kb hc
  rw [atC] at kj
  have same := Option.some.inj ((ProducersReadback.infer_iff.mpr kj).symm.trans
    (ProducersReadback.infer_iff.mpr ha))
  exact ⟨_,same ▸ kb,atC,atE⟩

end FrontierResearch.Lowering.ScopeProbe
