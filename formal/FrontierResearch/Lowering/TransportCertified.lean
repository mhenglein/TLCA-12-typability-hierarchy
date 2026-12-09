import FrontierResearch.Lowering.TransportRead
import FrontierResearch.Lowering.SchemeIntro

/-! Public checker with its reader and introduction procedure fixed. Its
inputs are a raw source trace and well-formedness of the source term context. -/
namespace FrontierResearch.Lowering.TransportCertified

open Problem5 Problem5.Omega OmegaTrace LocalKinding TransportShape TransportRead
open TransportTrace (Introduction)
open TransportExamples (s carrier result repeatedTerm)
open GrowingObservations

def introduction : Introduction := ⟨SchemeIntro.check, SchemeIntro.sound⟩

def accepts (t : Trace d g m a) := TransportTrace.accepts reader introduction t

theorem lower (t : Trace d g m a) (ok : accepts t = true) (wf : ∀ b ∈ g, HasKind d b .star) :
    F1.HasType (d.map LocalProjection.cut) (TransportTrace.context reader d g) m (translate reader (proper t.typing)) :=
  TransportTrace.lower reader introduction t ok wf

theorem typable (t : Trace d g m a) (ok : accepts t = true) (wf : ∀ b ∈ g, HasKind d b .star) :
    F1.Typable m := TransportTrace.typable reader introduction t ok wf

private theorem leaf (n : Nat) : HasKind [Rigid.high] (.app (.var 0) (input n)) .star :=
  .app (.var rfl) (input_kind n)

def producer : Trace [] [] Term.kestrel s :=
  .gen (.lam (leaf 0) (.lam (leaf 1) (.var rfl (leaf 0))))

theorem accepts_producer : accepts producer = true := by
  let hb := LocalConflict.body_kind
  have normal := key_of_normal hb ((ConversionKeys.isNormal_iff _).mp rfl) Conv.refl
  change (match reader.read (.all Rigid.high (ConversionKeys.key hb).val) with
    | none => true
    | some z => SchemeIntro.check [] [] Term.kestrel z ||
        (z.target == .all .star (translate reader hb) && true)) = true
  rw [normal]
  rfl

private def idCarrier : Trace [] [] Term.identity carrier :=
  .lam TransportExamples.sk (.var rfl TransportExamples.sk)

def completeTerm (n : Nat) :=
  let v := repeatedTerm n (.app (.var 0) (.var 1))
  Term.app (.app (.lam (.lam (.app v v))) Term.kestrel) Term.identity

def completeTrace (n : Nat) : Trace [] [] (completeTerm n) result :=
  .app (.app (TransportExamples.carried n) producer) idCarrier

/-- Construct K, pass it through an actual function, and re-instantiate
the returned schema at different types. All values are supplied in the term. -/
theorem closed_at_every_depth (n : Nat) :
    accepts (completeTrace n) = true ∧ HasType [] [] (completeTerm n) result ∧
      F1.HasType [] [] (completeTerm n) result := by
  have ok : accepts (completeTrace n) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨TransportExamples.accepts_carried reader introduction n (by rfl), accepts_producer⟩, rfl⟩
  have out := lower (completeTrace n) ok (by simp)
  have eq : translate reader (proper (completeTrace n).typing) = result := by
    unfold translate
    rw [key_of_normal _ ((ConversionKeys.isNormal_iff _).mp (by rfl : ConversionKeys.isNormal result = true)) .refl]
    rfl
  exact ⟨ok, (completeTrace n).typing, eq ▸ out⟩

end FrontierResearch.Lowering.TransportCertified
