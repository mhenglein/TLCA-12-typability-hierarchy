import FrontierResearch.Lowering.IndependentProbes
import FrontierResearch.Lowering.ProbeSamples
import FrontierResearch.Lowering.ProbeFactor
import FrontierResearch.Lowering.ProbeExtensionality

/-! The full agreement relation of two independently given unary constructors. -/
namespace FrontierResearch.Lowering.ProbeAgreement
open Problem5 Problem5.Omega
open IndependentProbes (compose compose_at compose_kind)

/-- G factors pointwise through Y via K. Every equality G R ≡ Y S,
at any proper inputs R,S, is then exactly the equation K R ≡ S. -/
def Graph (ctx : List Kind) (g y k : Ty) : Prop :=
  (∀ {t}, HasKind ctx t .star → Conv (.app g t) (.app y (.app k t))) ∧
  ∀ {r s}, HasKind ctx r .star → HasKind ctx s .star →
    (Conv (.app g r) (.app y s) ↔ Conv (.app k r) s)

theorem matching_factor (kg : HasKind ctx g Rigid.unary) (ky : HasKind ctx y Rigid.unary)
    (ka : HasKind ctx a .star) (kb : HasKind ctx b .star) (kc : HasKind ctx c .star) (kd : HasKind ctx d .star)
    (ac : Conv (.app g a) (.app y c)) (bd : Conv (.app g b) (.app y d))
    (sep : ¬ Conv (.app g a) (.app g b)) :
    (∃ k, HasKind ctx k Rigid.unary ∧ Conv (.app k a) c ∧ Conv (.app k b) d) ∨
    (∃ k, HasKind ctx k Rigid.unary ∧ Conv (.app k c) a ∧ Conv (.app k d) b) := by
  have left := (ProbeSamples.row_iff kg ky ka kc).mp ac
  have right := (ProbeSamples.row_iff kg ky kb kd).mp bd
  have different := fun same => sep ((ProbeSamples.row_iff kg kg ka kb).mpr same)
  have factor := ProbeFactor.weak_factor (LocalKinding.key_kind (UnaryProbe.probe_kind kg))
    (LocalKinding.key_kind (UnaryProbe.probe_kind ky)) (LocalKinding.key_kind ka)
    (LocalKinding.key_kind kb) (LocalKinding.key_kind kc) (LocalKinding.key_kind kd) left right different
  have original {k s t} (ks : HasKind ctx s .star) (kt : HasKind ctx t .star)
      (eq : Conv (.app k (ConversionKeys.key ks).val) (ConversionKeys.key kt).val) :
      Conv (.app k s) t :=
    (Conv.app .refl (ConversionKeys.key ks).property.2).trans (eq.trans (ConversionKeys.key kt).property.2.sym)
  rcases factor with ⟨k,kk,l,r⟩ | ⟨k,kk,l,r⟩
  · exact .inl ⟨k,kk,original ka kc l,original kb kd r⟩
  · exact .inr ⟨k,kk,original kc ka l,original kd kb r⟩

private theorem from_factor (kg : HasKind ctx g Rigid.unary)
    (ky : HasKind ctx y Rigid.unary) (kk : HasKind ctx k Rigid.unary)
    (ka : HasKind ctx a .star) (kb : HasKind ctx b .star)
    (ac : Conv (.app g a) (.app y c)) (bd : Conv (.app g b) (.app y d))
    (sep : ¬ Conv (.app g a) (.app g b)) (kc : Conv (.app k a) c) (kd : Conv (.app k b) d) :
    Graph ctx g y k := by
  have notSame : ¬ Conv a b := fun eq => sep (.app .refl eq)
  have sepY : ¬ Conv (.app y c) (.app y d) := fun eq => sep (ac.trans (eq.trans bd.sym))
  have acts {t} (ht : HasKind ctx t .star) : Conv (.app g t) (.app y (.app k t)) := by
    have atA := ac.trans ((Conv.app (Conv.refl (a := y)) kc.sym).trans (compose_at y k a).sym)
    have atB := bd.trans ((Conv.app (Conv.refl (a := y)) kd.sym).trans (compose_at y k b).sym)
    exact (ProbeExtensionality.two_samples kg (compose_kind ky kk) ka kb ht notSame atA atB).trans (compose_at y k t)
  refine ⟨fun ht => acts ht,?_⟩
  intro r s hr hs
  constructor
  · intro eq
    exact (UnaryRigidity.nonconstant_iff_inputs ky sepY (.app kk hr) hs).mp ((acts hr).sym.trans eq)
  · intro eq
    exact (acts hr).trans (.app .refl eq)

/-- Two distinct shared outputs determine the entire relation between matching
inputs. The direction and the intermediate constructor are chosen once. -/
theorem graphs (kg : HasKind ctx g Rigid.unary)
    (ky : HasKind ctx y Rigid.unary) (ka : HasKind ctx a .star) (kb : HasKind ctx b .star)
    (kc : HasKind ctx c .star) (kd : HasKind ctx d .star)
    (ac : Conv (.app g a) (.app y c)) (bd : Conv (.app g b) (.app y d))
    (sep : ¬ Conv (.app g a) (.app g b)) :
    (∃ k, HasKind ctx k Rigid.unary ∧ Graph ctx g y k) ∨
    (∃ k, HasKind ctx k Rigid.unary ∧ Graph ctx y g k) := by
  rcases matching_factor kg ky ka kb kc kd ac bd sep with ⟨k,kk,l,r⟩ | ⟨k,kk,l,r⟩
  · exact .inl ⟨k,kk,from_factor kg ky kk ka kb ac bd sep l r⟩
  · have other : ¬ Conv (.app y c) (.app y d) := fun eq => sep (ac.trans (eq.trans bd.sym))
    exact .inr ⟨k,kk,from_factor ky kg kk kc kd ac.sym bd.sym other l r⟩

end FrontierResearch.Lowering.ProbeAgreement
