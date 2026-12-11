import FrontierResearch.Lowering.MixedSchemeImage
import FrontierResearch.Lowering.SlotRecognition

/-! Replay an actual supplier using one fixed observation and an entire family
of type-dependent observations. The check sees only the source derivation. -/
namespace FrontierResearch.Lowering.MixedSchemeTrace

open Problem5 Problem5.Omega SlotTrace MixedSchemeTransport OmegaTrace

def basis (tail : List Kind) : Basis where
  target := Rigid.unary :: .star :: tail
  sub := fun n => FiniteClients.liftSubN n interpret
  under _ := rfl
  reflect pre {_ _} ha hb eq := (MixedSchemeImage.reflects pre ha hb).mp eq

private def readType (tail pre : List Kind) (hk : HasKind d a k) : Bool :=
  if h : d = pre ++ Rigid.high :: tail then MixedSchemeImage.accepts pre (h ▸ hk) else false

private theorem read_iff (hk : HasKind d a k) (align : d = pre ++ Rigid.high :: tail) :
    readType tail pre hk = true ↔ Fits (basis tail) pre a k := by
  subst d
  have same : readType tail pre hk = MixedSchemeImage.accepts pre hk := dif_pos rfl
  rw [same,MixedSchemeImage.accepts_iff]
  constructor
  · rintro ⟨b,kb,eq⟩
    exact ⟨b,kb,eq⟩
  · rintro ⟨b,kb,eq⟩
    exact ⟨b,kb,eq⟩

/-- Inspect the original annotations, including function-kinded arguments at
ordinary instantiations. The fixed input and the open family may both occur. -/
def check (tail pre : List Kind) (v : Trace d g m a) : Bool :=
  SlotRecognition.scan (fun p {_ _ _} h => readType tail p h) pre v

theorem check_iff (v : Trace d g m a) (align : d = pre ++ Rigid.high :: tail) :
    check tail pre v = true ↔ Admits (basis tail) pre v := by
  unfold check
  induction v generalizing pre with
  | var => simp [SlotRecognition.scan,Admits]
  | lam _ _ ih => simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff _ align,ih align]
  | app _ _ ihf ihx =>
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff _ align,ihf align,ihx align]
  | @gen q _ _ _ _ v ih =>
    have inner := congrArg (q :: ·) align
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,ih (pre := q :: pre) inner]
    exact and_congr ⟨fun h => ⟨h⟩,fun h => h.ok⟩ Iff.rfl
  | @inst _ _ _ q _ _ v hk ih =>
    have inner := congrArg (q :: ·) align
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff _ align,
      read_iff (pre := q :: pre) _ inner,ih align]
  | conv _ _ _ ih => exact ih align

/-- In every passing closed producer, the same first-order declaration types
the original term and serves every actual first-order use of its source type. -/
theorem uniform (ctx : F1.FirstContext tail) (v : Trace (Rigid.high :: tail) [] m a)
    (ok : check tail [] v = true) :
    ∃ p, F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify (Rigid.high :: tail) a] (.var 0) t → F1.HasType d [p] (.var 0) t :=
  SlotTrace.uniform (basis := basis tail) v ((check_iff v rfl).mp ok)
    ⟨inferInstance,inferInstance,ctx⟩ (valid tail)

/-- Each open assumption receives one declaration from the same test. -/
theorem open_typable (ctx : F1.FirstContext (pre ++ Rigid.unary :: .star :: tail))
    (v : Trace (pre ++ Rigid.high :: tail) g m a) (ok : check tail pre v = true)
    (wf : ∀ t ∈ g, HasKind (pre ++ Rigid.high :: tail) t .star)
    (env : ∀ t (mem : t ∈ g), MixedSchemeImage.accepts pre (wf t mem) = true) : F1.Typable m := by
  apply SlotTrace.open_typable (basis := basis tail) v ((check_iff v rfl).mp ok) ctx
  intro t mem
  obtain ⟨b,kb,eq⟩ := (MixedSchemeImage.accepts_iff pre _).mp (env t mem)
  exact ⟨b,kb,eq⟩

end FrontierResearch.Lowering.MixedSchemeTrace
