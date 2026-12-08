import FrontierResearch.Lowering.Rigid

/-! A complete test for the existence of a kind-preserving, β-convertible F₁
representative. The test concerns constructor types, including components of
high instantiations. A pure term may admit a different type altogether. -/
namespace FrontierResearch.Lowering.Representability

open Problem5 Problem5.Omega

private def varKind (k : Option Kind) : Option Kind :=
  k.bind (fun j => if F1.firstKind j then some j else none)

private def appKind : Option Kind → Option Kind → Option Kind
  | some (.arr .star j), some .star => some j
  | _, _ => none

/-- Infer the (unique) kind using exactly the repository's restricted rules. -/
def inferKind (d : List Kind) : Ty → Option Kind
  | .var i => varKind d[i]?
  | .arr a b =>
    if inferKind d a = some .star ∧ inferKind d b = some .star then some .star else none
  | .all q b =>
    if F1.firstKind q = true ∧ inferKind (q :: d) b = some .star then some .star else none
  | .abs q b => if q = .star then (inferKind (.star :: d) b).map (.arr .star) else none
  | .app f a => appKind (inferKind d f) (inferKind d a)

private theorem infer_complete (h : F1.HasKind d t k) : inferKind d t = some k := by
  induction h with
  | var hv => simp [inferKind, varKind, hv, F1.FirstKind.ok]
  | arr _ _ ia ib => simp [inferKind, ia, ib]
  | all _ ih => simp [inferKind, F1.FirstKind.ok, ih]
  | abs _ ih => simp [inferKind, ih]
  | app _ _ iF ia => simp [inferKind, iF, ia, appKind]

private theorem infer_sound (t : Ty) {d : List Kind} (h : inferKind d t = some k) :
    F1.HasKind d t k := by
  induction t generalizing d k with
  | var i =>
    cases he : d[i]? with
    | none => simp [inferKind, varKind, he] at h
    | some j =>
      by_cases hj : F1.firstKind j = true
      · have eq : j = k := by simpa [inferKind, varKind, he, hj] using h
        subst k
        letI : F1.FirstKind j := ⟨hj⟩
        exact .var he
      · simp [inferKind, varKind, he, hj] at h
  | arr a b ia ib =>
    by_cases ok : inferKind d a = some .star ∧ inferKind d b = some .star
    · have eq : Kind.star = k := by simpa [inferKind, ok] using h
      subst k; exact .arr (ia ok.1) (ib ok.2)
    · simp [inferKind, ok] at h
  | all q b ih =>
    by_cases ok : F1.firstKind q = true ∧ inferKind (q :: d) b = some .star
    · have eq : Kind.star = k := by simpa [inferKind, ok] using h
      subst k
      letI : F1.FirstKind q := ⟨ok.1⟩
      exact .all (ih ok.2)
    · simp [inferKind, ok] at h
  | abs q b ih =>
    by_cases eq : q = .star
    · subst q
      cases hb : inferKind (.star :: d) b with
      | none => simp [inferKind, hb] at h
      | some j =>
        have eq' : Kind.arr .star j = k := by simpa [inferKind, hb] using h
        subst k
        have kb := ih hb
        letI := F1.hasKind_first kb
        exact .abs kb
    · simp [inferKind, eq] at h
  | app f a iF ia =>
    change appKind (inferKind d f) (inferKind d a) = some k at h
    cases hf : inferKind d f with
    | none => simp [hf, appKind] at h
    | some fk =>
      cases fk with
      | star => simp [hf, appKind] at h
      | arr x y =>
        cases x with
        | arr _ _ => simp [hf, appKind] at h
        | star =>
          cases ha : inferKind d a with
          | none => simp [hf, ha, appKind] at h
          | some ak =>
            cases ak with
            | arr _ _ => simp [hf, ha, appKind] at h
            | star =>
              have eq : y = k := by simpa [hf, ha, appKind] using h
              subst k
              have kf := iF hf
              letI : F1.FirstKind y := ⟨(F1.hasKind_first kf).ok⟩
              exact .app kf (ia ha)

theorem infer_iff : inferKind d t = some k ↔ F1.HasKind d t k :=
  ⟨infer_sound _, infer_complete⟩

def canRepresent {d : List Kind} {t : Ty} {k : Kind} (hk : HasKind d t k) : Bool :=
  decide (inferKind d (ConversionKeys.key hk).val = some k)

/-- This test is exact even if the original constructor contains higher-order
redexes. Both its kind and its free kind context are held fixed. -/
theorem canRepresent_iff (hk : HasKind d t k) :
    canRepresent hk = true ↔ ∃ s, F1.HasKind d s k ∧ Conv t s := by
  simp only [canRepresent, decide_eq_true_eq, infer_iff]
  constructor
  · intro h
    exact ⟨_, h, (ConversionKeys.key hk).property.2⟩
  · rintro ⟨s, hs, eq⟩
    have same := (ConversionKeys.key_eq_iff hk (F1.Embedding.hasKind_embed hs)).mpr eq
    exact same ▸ (F1.conv_wellKinded (ConversionReflection.key_in_f1 hs)).2

/-- Check every observation in a finite table. This is a common choice of
representatives for one complete instantiation, obtained without choice. -/
def tableOK {ts : Fin n → Ty} (hk : ∀ i, HasKind d (ts i) k) : Bool :=
  (List.ofFn (fun i => canRepresent (hk i))).all id

theorem table_iff {ts : Fin n → Ty} (hk : ∀ i, HasKind d (ts i) k) :
    tableOK hk = true ↔ ∃ out : Fin n → Ty,
      ∀ i, F1.HasKind d (out i) k ∧ Conv (ts i) (out i) := by
  have each : tableOK hk = true ↔ ∀ i, canRepresent (hk i) = true := by
    simp [tableOK, List.all_eq_true, List.mem_ofFn]
  rw [each]
  constructor
  · intro h
    refine ⟨fun i => (ConversionKeys.key (hk i)).val, fun i => ⟨?_, (ConversionKeys.key (hk i)).property.2⟩⟩
    have hi := h i
    simpa only [canRepresent, decide_eq_true_eq, infer_iff] using hi
  · rintro ⟨out, valid⟩ i
    exact (canRepresent_iff (hk i)).mpr ⟨out i, valid i⟩

def quantified : Ty := .all Rigid.high (.arr
  (.app (.var 0) Conversion.identity) (.app (.var 0) Conversion.identity))

def highFunction : Ty := .abs Rigid.unary (.all Rigid.high (.arr
  (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))))

def component : Ty := .app highFunction Conversion.identity

theorem component_kind : HasKind [] component .star :=
  .app (.abs (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))))
    (F1.Embedding.hasKind_embed Conversion.identity_kind)

private theorem component_normal : ConversionNormal.BetaNormal quantified := by
  have obs : ConversionNormal.BetaNormal (.app (.var 0) Conversion.identity) :=
    .app .var (.abs .var) (by intro k b h; cases h)
  exact .all (.arr obs obs)

theorem no_component_representative : ¬ ∃ s, F1.HasKind [] s .star ∧ Conv component s := by
  intro alt
  have nk := (ConversionKeys.key component_kind).property
  have eq : (ConversionKeys.key component_kind).val = quantified := by
    obtain ⟨w, left, right⟩ := ConversionCore.convJoin (nk.2.sym.trans (show Conv component quantified from .beta))
    exact (ConversionNormal.normalStarEq nk.1 left).symm.trans (ConversionNormal.normalStarEq component_normal right)
  have fk : F1.HasKind [] quantified .star := by
    have h := (canRepresent_iff component_kind).mpr alt
    simpa only [canRepresent, decide_eq_true_eq, eq, infer_iff] using h
  cases fk with
  | all => exact F1.not_firstKind_order_two inferInstance

/-- The very same term inhabits the problematic higher-order component in Fω
and the ordinary polymorphic identity type in F₁. -/
theorem identity_retyped : HasType [] [] Term.identity component ∧ F1.Typable Term.identity := by
  have hk : HasKind [Rigid.high] (.app (.var 0) Conversion.identity) .star :=
    .app (.var rfl) (.abs (.var rfl))
  have h : HasType [] [] Term.identity quantified := .gen (.lam hk (.var rfl hk))
  exact ⟨.conv h (.sym .beta) component_kind,
    ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩⟩

private theorem good_kind : HasKind []
    (.app (.abs Rigid.unary (.app (.var 0) Rigid.unitTy)) Conversion.identity) .star :=
  .app (.abs (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))))
    (F1.Embedding.hasKind_embed Conversion.identity_kind)

theorem higher_order_input_can_pass : canRepresent good_kind = true := by
  apply (canRepresent_iff good_kind).mpr
  exact ⟨Rigid.unitTy, .all (.arr (.var rfl) (.var rfl)), .trans .beta .beta⟩

#guard canRepresent good_kind
#guard !canRepresent component_kind
#guard canRepresent (F1.Embedding.hasKind_embed Conversion.expanded_kind)

end FrontierResearch.Lowering.Representability
