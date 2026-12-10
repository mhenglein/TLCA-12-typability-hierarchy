import FrontierResearch.Lowering.UnaryRigidity

/-! Reading a convertible Fω observation as an equality of finite trees. -/
namespace FrontierResearch.Lowering.ProbeSamples
open Problem5 Problem5.Omega ConversionKeys

abbrev body (hg : HasKind ctx g Rigid.unary) := (key (UnaryProbe.probe_kind hg)).val

theorem evaluate (hg : HasKind ctx g Rigid.unary) (ha : HasKind ctx a .star) :
    Conv (.app g a) (instantiate (body hg) (key ha).val) := by
  have raw : instantiate (UnaryProbe.probe g) a = .app g a := by
    change Ty.app ((g.rename Nat.succ).subst (FiniteClients.oneSub a)) a = _
    rw [StateTransition.drop_rename]
  rw [← raw]
  exact LocalKinding.inst_congr (key (UnaryProbe.probe_kind hg)).property.2 (key ha).property.2

theorem normal (hg : HasKind ctx g Rigid.unary) (ha : HasKind ctx a .star) :
    ConversionNormal.BetaNormal (instantiate (body hg) (key ha).val) :=
  LocalSubstitution.proper_inst_normal (LocalKinding.key_kind (UnaryProbe.probe_kind hg))
    (key (UnaryProbe.probe_kind hg)).property.1 (key ha).property.1

theorem row_iff (hg : HasKind ctx g Rigid.unary) (hy : HasKind ctx y Rigid.unary)
    (ha : HasKind ctx a .star) (hc : HasKind ctx c .star) :
    Conv (.app g a) (.app y c) ↔
      instantiate (body hg) (key ha).val = instantiate (body hy) (key hc).val := by
  constructor
  · intro eq
    exact ObserverPairs.same_normal (normal hg ha) (normal hy hc)
      ((evaluate hg ha).sym.trans (eq.trans (evaluate hy hc)))
  · intro eq
    exact (evaluate hg ha).trans (eq ▸ (evaluate hy hc).sym)

end FrontierResearch.Lowering.ProbeSamples
