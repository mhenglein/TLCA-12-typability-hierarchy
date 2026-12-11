import FrontierResearch.Lowering.SlotTrace
import FrontierResearch.Lowering.Representability

/-! A source-only test for the fragment handled by trace replay. Normalize the
source constructor, decode it, and check the kind and literal round trip.
A reader is required to recover normal first-order inputs on the image. -/
namespace FrontierResearch.Lowering.SlotRecognition

open Problem5 Problem5.Omega SlotTrace

structure Reader (basis : Basis) where
  decode : Nat → Ty → Option Ty
  normal : ∀ (pre : List Kind) {t k}, F1.HasKind (pre ++ basis.target) t k →
    ConversionNormal.BetaNormal t → ConversionNormal.BetaNormal (t.subst (basis.sub pre.length))
  recover : ∀ (pre : List Kind) {t k}, F1.HasKind (pre ++ basis.target) t k →
    ConversionNormal.BetaNormal t → decode pre.length (t.subst (basis.sub pre.length)) = some t

/-- The only proof input is the original Fω kinding. -/
def accepts (r : Reader basis) (pre : List Kind) (h : HasKind d a k) : Bool :=
  let source := (ConversionKeys.key h).val
  match r.decode pre.length source with
  | none => false
  | some t => decide (Representability.inferKind (pre ++ basis.target) t = some k ∧
      t.subst (basis.sub pre.length) = source)

theorem accepts_iff (r : Reader basis) (pre : List Kind) (h : HasKind d a k) :
    accepts r pre h = true ↔ Fits basis pre a k := by
  constructor
  · intro ok
    simp only [accepts] at ok
    split at ok
    · contradiction
    · rename_i t hit
      obtain ⟨hk,eq⟩ := of_decide_eq_true ok
      exact ⟨t,Representability.infer_iff.mp hk,eq ▸ (ConversionKeys.key h).property.2.sym⟩
  · rintro ⟨t,rep⟩
    let low := ConversionKeys.key (F1.Embedding.hasKind_embed rep.kind)
    have kt : F1.HasKind (pre ++ basis.target) low.val k :=
      (F1.conv_wellKinded (ConversionReflection.key_in_f1 rep.kind)).2
    have same : low.val.subst (basis.sub pre.length) = (ConversionKeys.key h).val :=
      ObserverPairs.same_normal (r.normal pre kt low.property.1) (ConversionKeys.key h).property.1
        ((Rigid.raw_sub low.property.2.sym _).trans (rep.compare.trans (ConversionKeys.key h).property.2))
    have hit := r.recover pre kt low.property.1
    rw [same] at hit
    simp only [accepts,hit,decide_eq_true_eq]
    exact ⟨Representability.infer_iff.mpr kt,same⟩

private theorem body_kind (h : HasKind d (.all q b) .star) : HasKind (q :: d) b .star := by
  cases h
  assumption

/-- Inspect the given source proof tree, including the actual argument of each
ordinary instantiation. A conversion is transparent to this test. -/
def scan (test : (p : List Kind) → {D : List Kind} → {t : Ty} → {k : Kind} → HasKind D t k → Bool) (pre : List Kind) (v : OmegaTrace.Trace d g m a) : Bool :=
  match v with
  | .var _ _ => true
  | .lam hk v => test pre hk && scan test pre v
  | .app f x => test pre (LocalKinding.proper (.app f.typing x.typing)) &&
      (scan test pre f && scan test pre x)
  | @OmegaTrace.Trace.gen q _ _ _ _ v => F1.firstKind q && scan test (q :: pre) v
  | @OmegaTrace.Trace.inst _ _ _ q _ _ v hk =>
    test (q :: pre) (body_kind (LocalKinding.proper v.typing)) &&
      (test pre hk && scan test pre v)
  | .conv v _ _ => scan test pre v

def traceOK (r : Reader basis) (pre : List Kind) (v : OmegaTrace.Trace d g m a) : Bool :=
  scan (fun p {_ _ _} h => accepts r p h) pre v

theorem traceOK_iff (r : Reader basis) (pre : List Kind) (v : OmegaTrace.Trace d g m a) :
    traceOK r pre v = true ↔ Admits basis pre v := by
  unfold traceOK
  induction v generalizing pre with
  | var => simp [scan,Admits]
  | lam _ _ ih => simp only [scan,Admits,Bool.and_eq_true,accepts_iff,ih]
  | app _ _ ihf ihx => simp only [scan,Admits,Bool.and_eq_true,accepts_iff,ihf,ihx]
  | gen _ ih =>
    simp only [scan,Admits,Bool.and_eq_true,ih]
    exact and_congr ⟨fun h => ⟨h⟩,fun h => h.ok⟩ Iff.rfl
  | inst _ _ ih => simp only [scan,Admits,Bool.and_eq_true,accepts_iff,ih]
  | conv _ _ _ ih => exact ih pre

end FrontierResearch.Lowering.SlotRecognition
