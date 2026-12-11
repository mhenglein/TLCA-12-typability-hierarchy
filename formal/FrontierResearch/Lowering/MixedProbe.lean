import FrontierResearch.Lowering.MixedSchemeTransport
import FrontierResearch.Lowering.SlotRecognition

/-! Read an order-two variable H by testing H(F) = S(F V) at a fresh
proper V. A reversible marker syntax specifies the fixed observations.
The same decoder and trace replay then work for any such syntax. -/
namespace FrontierResearch.Lowering.MixedProbe
open Problem5 Problem5.Omega ConversionCore ConversionNormal

/-- Read H(F) as S(F V), keeping every outer variable in scope. -/
def probe : Nat → Ty
  | 0 => .abs Rigid.unary (.app (.var 1) (.app (.var 0) (.var 2)))
  | i+1 => .var (i+2)

private theorem probe_valid (tail : List Kind) :
    LocalSubstitution.Valid (Rigid.high :: tail) (Rigid.unary :: .star :: tail) probe := by
  intro i j look
  cases i with
  | zero => cases look; exact .abs (.app (.var rfl) (.app (.var rfl) (.var rfl)))
  | succ i => exact .var (i := i+2) look

private theorem lift_apply (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  rw [tySR,tyRS]; rfl

private theorem lift_valid (v : LocalSubstitution.Valid d e s) (pre : List Kind) :
    LocalSubstitution.Valid (pre ++ d) (pre ++ e) (FiniteClients.liftSubN pre.length s) := by
  induction pre with
  | nil => exact v
  | cons _ _ ih => exact LocalSubstitution.lift_valid ih

private theorem eta_slot (pre tail : List Kind) {i k}
    (hi : (pre ++ Rigid.unary :: tail)[i]? = some k) (hk : F1.FirstKind k) :
    F1.HasKind (pre ++ Rigid.unary :: tail)
      (FiniteClients.liftSubN pre.length ProperEta.etaSub i) k := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | zero => cases hi; exact .abs (.app (.var rfl) (.var rfl))
    | succ i => exact .var (i := i+1) hi
  | cons q pre ih =>
    cases i with
    | zero => exact .var hi
    | succ i => exact F1.Boundary.kind_rename (ih hi) (fun {_ _} h => h)

private abbrev lifted := FiniteClients.liftSubN

/-- Syntax needed to recover one family of calls. All fields concern types.
The term-typing statements below follow from these laws and the source trace. -/
structure Data (tail : List Kind) where
  rest : List Kind
  interpret : Nat → Ty
  valid : LocalSubstitution.Valid (Rigid.unary :: rest) (Rigid.high :: tail) interpret
  mark : Nat → Nat → Ty
  unmark : Nat → Ty → Ty
  lift_mark : ∀ d, liftSub (mark d) = mark (d+1)
  unmark_mark : ∀ b d, unmark d (b.subst (mark d)) = b
  normal_mark : ∀ {ctx b k d}, HasKind ctx b k → BetaNormal b → BetaNormal (b.subst (mark d))
  measured : ∀ i, Conv ((interpret i).subst probe) ((ProperEta.etaSub i).subst (mark 0))
  eta_head : Conv ((ProperEta.etaSub 0).subst interpret) (interpret 0)

variable (v : Data tail)

private theorem measured_var (d i : Nat) :
    Conv ((lifted d v.interpret i).subst (lifted d probe)) ((lifted d ProperEta.etaSub i).subst (v.mark d)) := by
  induction d generalizing i with
  | zero => exact v.measured i
  | succ d ih =>
    rw [← v.lift_mark]
    cases i with
    | zero => exact .refl
    | succ i =>
      change Conv ((lifted d v.interpret i).rename Nat.succ |>.subst (liftSub (lifted d probe)))
        ((lifted d ProperEta.etaSub i).rename Nat.succ |>.subst (liftSub (v.mark d)))
      rw [lift_apply,lift_apply]
      exact convRename (ih i) _

private theorem eta_interpret (d i : Nat) :
    Conv ((lifted d ProperEta.etaSub i).subst (lifted d v.interpret)) (lifted d v.interpret i) := by
  induction d generalizing i with
  | zero =>
    cases i with
    | zero => exact v.eta_head
    | succ i => exact .refl
  | succ d ih =>
    cases i with
    | zero => exact .refl
    | succ i =>
      change Conv ((lifted d ProperEta.etaSub i).rename Nat.succ |>.subst (liftSub (lifted d v.interpret))) _
      rw [lift_apply]
      exact convRename (ih i) _

/-- Substituting the probe preserves the source kind below every local binder. -/
theorem probe_kind (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) :
    HasKind (pre ++ Rigid.unary :: .star :: tail) (a.subst (lifted pre.length probe)) k :=
  LocalKinding.kind_subst ka (lift_valid (probe_valid tail) pre)

/-- Decode a kinded source by normalizing after the fresh probe. The local
prefix may bind its own types and constructors above the shared H. -/
def candidate (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Ty :=
  v.unmark pre.length (ConversionKeys.key (probe_kind pre ka)).val

private theorem decode_normal (pre : List Kind)
    (kb : F1.HasKind (pre ++ Rigid.unary :: v.rest) b k)
    (ka : HasKind (pre ++ Rigid.high :: tail) a k)
    (shape : Conv (b.subst (lifted pre.length v.interpret)) a) :
    let e := b.subst (lifted pre.length ProperEta.etaSub)
    F1.HasKind (pre ++ Rigid.unary :: v.rest) (candidate v pre ka) k ∧
      Conv (candidate v pre ka) e := by
  let e := b.subst (lifted pre.length ProperEta.etaSub)
  have ke : F1.HasKind _ e k := F1.Boundary.kind_subst kb (eta_slot pre v.rest)
  let nk := F1.Embedding.hasKind_embed ke
  let n := ConversionKeys.key nk
  have measure : Conv ((b.subst (lifted pre.length v.interpret)).subst (lifted pre.length probe))
      (e.subst (v.mark pre.length)) := by
    unfold e
    rw [tySS,tySS]
    exact ConversionReflection.subst_congr b (measured_var v _)
  have cn := (Rigid.raw_sub shape.sym _).trans (measure.trans (Rigid.raw_sub n.property.2 _))
  have recovered : candidate v pre ka = n.val := by
    unfold candidate
    rw [LocalKinding.key_of_normal _ (v.normal_mark (LocalKinding.key_kind nk) n.property.1) cn,v.unmark_mark]
  rw [recovered]
  exact ⟨(F1.conv_wellKinded (ConversionReflection.key_in_f1 ke)).2,n.property.2.sym⟩

/-- At proper kind, decoding recovers the original interface up to beta. -/
theorem recovers (pre : List Kind)
    (kb : F1.HasKind (pre ++ Rigid.unary :: v.rest) b .star)
    (ka : HasKind (pre ++ Rigid.high :: tail) a .star)
    (eq : Conv (b.subst (lifted pre.length v.interpret)) a) : Conv (candidate v pre ka) b :=
  (decode_normal v pre kb ka eq).2.trans (ProperEta.under_prefix kb)

/-- The observation map reflects equality at every proper result type, also
below binders. The unary collision in MixedSchemeTransport shows the limit. -/
theorem reflects (pre : List Kind)
    (kx : F1.HasKind (pre ++ Rigid.unary :: v.rest) x .star)
    (ky : F1.HasKind (pre ++ Rigid.unary :: v.rest) y .star) :
    Conv (x.subst (lifted pre.length v.interpret)) (y.subst (lifted pre.length v.interpret)) ↔ Conv x y := by
  constructor
  · intro eq
    have k := LocalKinding.kind_subst (F1.Embedding.hasKind_embed ky) (lift_valid v.valid pre)
    exact (recovers v pre kx k eq).sym.trans (recovers v pre ky k .refl)
  · intro eq
    exact Rigid.raw_sub eq _

/-- Check the candidate's kind and the normal form of its reinterpreted type. -/
def accepts (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Bool :=
  if h : Representability.inferKind (pre ++ Rigid.unary :: v.rest) (candidate v pre ka) = some k then
    let kr := LocalKinding.kind_subst (F1.Embedding.hasKind_embed (Representability.infer_iff.mp h))
      (lift_valid v.valid pre)
    decide ((ConversionKeys.key kr).val = (ConversionKeys.key ka).val)
  else false

/-- A passing test returns this particular well-kinded representative. -/
theorem candidate_correct (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k)
    (ok : accepts v pre ka = true) :
    F1.HasKind (pre ++ Rigid.unary :: v.rest) (candidate v pre ka) k ∧
      Conv ((candidate v pre ka).subst (lifted pre.length v.interpret)) a := by
  unfold accepts at ok
  split at ok
  · rename_i yes
    exact ⟨Representability.infer_iff.mp yes,(ConversionKeys.key_eq_iff _ _).mp (of_decide_eq_true ok)⟩
  · contradiction

/-- Membership in the image is decidable at every kind. At function kind,
two representatives may have the same image, but one representative suffices. -/
theorem accepts_iff (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) :
    accepts v pre ka = true ↔ ∃ b, F1.HasKind (pre ++ Rigid.unary :: v.rest) b k ∧
      Conv (b.subst (lifted pre.length v.interpret)) a := by
  constructor
  · intro ok
    exact ⟨_,candidate_correct v pre ka ok⟩
  · rintro ⟨b,kb,eq⟩
    obtain ⟨kc,ce⟩ := decode_normal v pre kb ka eq
    unfold accepts
    rw [dif_pos (Representability.infer_iff.mpr kc),decide_eq_true_eq]
    apply (ConversionKeys.key_eq_iff _ _).mpr
    apply (Rigid.raw_sub ce _).trans
    rw [tySS]
    exact (ConversionReflection.subst_congr b (eta_interpret v _)).trans eq

open SlotTrace OmegaTrace

def basis : Basis where
  target := Rigid.unary :: v.rest
  sub := fun n => FiniteClients.liftSubN n v.interpret
  under _ := rfl
  reflect pre {_ _} ha hb eq := (reflects v pre ha hb).mp eq

private def readType (pre : List Kind) (hk : HasKind d a k) : Bool :=
  if h : d = pre ++ Rigid.high :: tail then accepts v pre (h ▸ hk) else false

private theorem read_iff (hk : HasKind d a k) (align : d = pre ++ Rigid.high :: tail) :
    readType v pre hk = true ↔ Fits (basis v) pre a k := by
  subst d
  have same : readType v pre hk = accepts v pre hk := dif_pos rfl
  rw [same,accepts_iff]
  constructor
  · rintro ⟨b,kb,eq⟩
    exact ⟨b,kb,eq⟩
  · rintro ⟨b,kb,eq⟩
    exact ⟨b,kb,eq⟩

/-- Inspect the original annotations, including function-kinded arguments at
ordinary instantiations. The fixed input and the open family may both occur. -/
def check (pre : List Kind) (trace : Trace d g m a) : Bool :=
  SlotRecognition.scan (fun p {_ _ _} h => readType v p h) pre trace

theorem check_iff (trace : Trace d g m a) (align : d = pre ++ Rigid.high :: tail) :
    check v pre trace = true ↔ Admits (basis v) pre trace := by
  unfold check
  induction trace generalizing pre with
  | var => simp [SlotRecognition.scan,Admits]
  | lam _ _ ih => simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff v _ align,ih align]
  | app _ _ ihf ihx =>
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff v _ align,ihf align,ihx align]
  | @gen q _ _ _ _ _ ih =>
    have inner := congrArg (q :: ·) align
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,ih (pre := q :: pre) inner]
    exact and_congr ⟨fun h => ⟨h⟩,fun h => h.ok⟩ Iff.rfl
  | @inst _ _ _ q _ _ _ hk ih =>
    have inner := congrArg (q :: ·) align
    simp only [SlotRecognition.scan,Admits,Bool.and_eq_true,read_iff v _ align,
      read_iff v (pre := q :: pre) _ inner,ih align]
  | conv _ _ _ ih => exact ih align

/-- In every passing closed producer, the same first-order declaration types
the original term and serves every actual first-order use of its source type. -/
theorem uniform (ctx : F1.FirstContext (Rigid.unary :: v.rest)) (trace : Trace (Rigid.high :: tail) [] m a)
    (ok : check v [] trace = true) :
    ∃ p, F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify (Rigid.high :: tail) a] (.var 0) t → F1.HasType d [p] (.var 0) t :=
  SlotTrace.uniform (basis := basis v) trace ((check_iff v trace rfl).mp ok)
    ctx v.valid

/-- Each open assumption receives one declaration from the same test. -/
theorem open_typable (ctx : F1.FirstContext (pre ++ Rigid.unary :: v.rest))
    (trace : Trace (pre ++ Rigid.high :: tail) g m a) (ok : check v pre trace = true)
    (wf : ∀ t ∈ g, HasKind (pre ++ Rigid.high :: tail) t .star)
    (env : ∀ t (mem : t ∈ g), accepts v pre (wf t mem) = true) : F1.Typable m := by
  apply SlotTrace.open_typable (basis := basis v) trace ((check_iff v trace rfl).mp ok) ctx
  intro t mem
  obtain ⟨b,kb,eq⟩ := (accepts_iff v pre _).mp (env t mem)
  exact ⟨b,kb,eq⟩

end FrontierResearch.Lowering.MixedProbe
