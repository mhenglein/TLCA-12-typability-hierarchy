import FrontierResearch.Lowering.ConstantQueryImage

/-! Two inputs depend on a proper type bound inside the supplier's result.
A separate inhabited source forwards a live unary G and fails this pair of
substitutions. Both results use the project's β-only constructor equality. -/
namespace FrontierResearch.Lowering.EndpointRecoveryAudit
open Problem5 Problem5.Omega OmegaTrace ConstantQueries
abbrev U := Rigid.unitTy
abbrev X := Ty.var 0
abbrev endo (t : Ty) := Ty.arr t t
abbrev body (l r : Ty) := Ty.arr U (.arr (.arr (endo l) (.arr (endo r) U)) U)
abbrev l := observe (.var 1) X
abbrev r := observe (.var 1) (endo X)
abbrev a := Ty.all .star (body l r)
abbrev b := Ty.all .star (body (.app (.var 1) X) (.app (.var 1) (endo X)))
abbrev V := Term.lam IdentityClientTraces.twoUseBody

private theorem ku : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kl : HasKind [.star,Rigid.high] l .star := .app (.var rfl) (.abs (.var rfl))
private theorem kr : HasKind [.star,Rigid.high] r .star := .app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))

def source : Trace [Rigid.high] [] V a :=
  let kc := HasKind.arr (.arr kl kl) (.arr (.arr kr kr) ku)
  let p : Trace [.star,Rigid.high] [Ty.arr (endo l) (.arr (endo r) U),U] (.var 1) U :=
    .var (i := 1) rfl ku
  let k : Trace [.star,Rigid.high] [Ty.arr (endo l) (.arr (endo r) U),U] (.var 0) _ := .var rfl kc
  .gen (.lam ku (.lam kc (.app (.app k (.inst p kl)) (.inst p kr))))

private theorem kb : F1.HasKind [Rigid.unary] b .star := Representability.infer_iff.mp (by decide)
private theorem forth : Conv (a.subst forward) b := ConversionKeys.passes_conv 5 _
private theorem back : Conv (b.subst backward) a := ConversionKeys.passes_conv 5 _

theorem accepted : EndpointRecovery.test (LocalKinding.proper source.typing)
    (forward_valid []) (backward_valid []) = true :=
  (EndpointRecovery.test_iff ..).mpr ⟨b,kb,forth,back⟩

/-- One computed declaration for the two open families and every actual caller.
The chosen declaration here is the explicit ∀S.∀X type. -/
theorem all_callers :
    F1.HasType [] [] V (.all Rigid.unary b) ∧
    HasType [] [.all Rigid.unary b] (.var 0) (.all Rigid.high a) ∧
    ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
      HasType d [.all Rigid.high a] (.var 0) t → F1.HasType d [.all Rigid.unary b] (.var 0) t := by
  have exactResult : EndpointRecovery.result (LocalKinding.proper source.typing) (forward_valid []) = b :=
    LocalKinding.key_of_normal _ ((ConversionKeys.isNormal_iff _).mp (by decide)) forth
  have ok := EndpointRecovery.uniform source rfl (show F1.FirstContext [Rigid.unary] from ⟨inferInstance,trivial⟩)
    (forward_valid []) (backward_valid []) accepted
  simpa only [exactResult, OpenObservations.quantify] using ok

abbrev passG := Ty.all Rigid.unary (endo (.app (.var 1) (.var 0)))
abbrev projected := Ty.all Rigid.unary (endo (.app (.var 1) (.app (.var 0) U)))
abbrev changed := Ty.all Rigid.unary (endo (observe (.var 1) (.app (.var 0) U)))
private theorem kg : HasKind [Rigid.high] passG .star :=
  .all (.arr (.app (.var (i := 1) rfl) (.var rfl)) (.app (.var (i := 1) rfl) (.var rfl)))

theorem live_unary_rejected : EndpointRecovery.test kg (forward_valid []) (backward_valid []) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨t,_,out,returned⟩ := (EndpointRecovery.test_iff ..).mp yes
  have f : Conv (passG.subst forward) projected := ConversionKeys.passes_conv 5 _
  have s : Conv (projected.subst backward) changed := ConversionKeys.passes_conv 5 _
  have cv := s.sym.trans ((Rigid.raw_sub (f.sym.trans out) backward).trans returned)
  exact (by decide : changed ≠ passG)
    (ObserverPairs.same_normal ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.isNormal_iff _).mp (by decide)) cv)

theorem rejected_source_is_inhabited : HasType [] [] Term.identity (.all Rigid.high passG) ∧
    F1.Typable Term.identity := by
  have k : HasKind [Rigid.unary,Rigid.high] (.app (.var 1) (.var 0)) .star :=
    .app (.var (i := 1) rfl) (.var rfl)
  exact ⟨.gen (.gen (.lam k (.var rfl k))),⟨[],[],U,trivial,by simp,F1.polymorphicIdentity⟩⟩

/-- No proper F₁ interface can give this endpoint by interpreting S X as
H(λZ.X). The term itself still has the first-order identity typing above. -/
theorem no_interface_for_live_unary :
    ¬ ∃ t, F1.HasKind [Rigid.unary] t .star ∧ Conv (t.subst backward) passG := by
  intro candidate
  have yes := (ConstantQueryImage.image_iff (tail := []) kg).mpr candidate
  rw [live_unary_rejected] at yes
  contradiction

#guard EndpointRecovery.test (LocalKinding.proper source.typing) (forward_valid []) (backward_valid [])
#guard !(EndpointRecovery.test kg (forward_valid []) (backward_valid []))
end FrontierResearch.Lowering.EndpointRecoveryAudit
