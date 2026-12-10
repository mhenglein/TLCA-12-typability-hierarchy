import FrontierResearch.Lowering.QuantifiedClients
import FrontierResearch.Lowering.ExactLookup

/-! A result-dependent source for Q080.

The outer constructor `J` maps the result-side variable's kind to the
argument kind.  After `H` is supplied, the identity can instantiate its
argument at `J Y`; this is the source of the dependent request below.
-/
namespace FrontierResearch.Lowering.DependentExtraction

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open LocalProjection LocalClasses LocalOrdinary
open OpenObservations QuantifiedDomain
open FiniteClients (oneSub)

/-- The fixed Fω declaration used in Q080. -/
private def sourceBody (δ κ : Kind) : Ty :=
  .all (.arr κ .star)
    (.arr
      (.all κ (.app (.var 1) (.var 0)))
      (.all δ (.app (.var 1) (.app (.var 2) (.var 0)))))

def source (δ κ : Kind) : Ty :=
  .all (.arr δ κ) (sourceBody δ κ)

private def sourceInner (δ κ : Kind) : Ty :=
  .arr
    (.all κ (.app (.var 1) (.var 0)))
    (.all δ (.app (.var 1) (.app (.var 2) (.var 0))))

private def afterJ (δ κ : Kind) (w : Ty) : Ty :=
  .all (.arr κ .star) ((sourceInner δ κ).subst (liftSub (oneSub w)))

private def afterJH (δ κ : Kind) (w h : Ty) : Ty :=
  instantiate ((sourceInner δ κ).subst (liftSub (oneSub w))) h

/-- A first-order request after choosing `H G = b` and `J Y = v`.

`b` is scoped by `κ :: ds`; `v` is scoped by `δ :: ds`.
-/
def request (δ κ : Kind) (b v : Ty) : Ty :=
  .arr (.all κ b) (.all δ (instantiate (b.rename (upRen Nat.succ)) v))

/-- The identity inhabits the result-dependent source declaration. -/
theorem source_identity (δ κ : Kind) :
    HasType [] [] Term.identity (source δ κ) := by
  have dom :
      HasKind [.arr κ .star, .arr δ κ]
        (.all κ (.app (.var 1) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam dom
  apply HasType.gen
  have domY :
      HasKind [δ, .arr κ .star, .arr δ κ]
        (.all κ (.app (.var 2) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  have jY :
      HasKind [δ, .arr κ .star, .arr δ κ]
        (.app (.var 2) (.var 0)) κ :=
    .app (.var rfl) (.var rfl)
  exact .inst (.var (d := [δ, .arr κ .star, .arr δ κ]) rfl domY) jY

private theorem shifted_body {δ κ : Kind} {ds : List Kind} {b : Ty}
    (hb : F1.HasKind (κ :: ds) b .star) :
    F1.HasKind (κ :: δ :: ds) (b.rename (upRen Nat.succ)) .star := by
  apply F1.Boundary.kind_rename hb
  intro i q lookup
  cases i <;> exact lookup

/-- The dependent request is a proper F₁ type in its recorded context. -/
theorem request_kind [F1.FirstKind δ] [F1.FirstKind κ]
    {ds : List Kind} {b v : Ty}
    (hb : F1.HasKind (κ :: ds) b .star)
    (hv : F1.HasKind (δ :: ds) v κ) :
    F1.HasKind ds (request δ κ b v) .star := by
  have body := shifted_body (δ := δ) hb
  exact .arr (.all hb) (.all (F1.Boundary.kind_instantiate body hv))

/-- A single unrestricted input can be replaced by one first-order input for
every first-order observation of it.  The body and endpoint may contain
arbitrary syntax; only the input kind is required to be first-order. -/
theorem one_input_for_all_observations [F1.FirstKind k]
    (first : F1.FirstContext d) (arg : HasKind d w k) :
    ∃ v, F1.HasKind d v k ∧ ∀ {b t : Ty},
      F1.HasKind (k :: d) b .star →
      F1.HasKind d t .star →
      Conv (instantiate b w) t →
      F1.Conv d .star (instantiate b v) t := by
  have kv := project_kind arg
  rw [ExactLookup.context_cut first, LocalClasses.cut_first] at kv
  refine ⟨project arg, kv, ?_⟩
  intro b t body result eq
  apply ConversionReflection.reflect_conv
    (F1.Boundary.kind_instantiate body kv) result
  let hb := F1.Embedding.hasKind_embed body
  let ht := F1.Embedding.hasKind_embed result
  have step := LocalOrdinary.first_project_inst inferInstance hb arg
  rw [LocalClasses.project_first body,
    LocalProjection.project_conv _ ht eq,
    LocalClasses.project_first result] at step
  exact (LocalKinding.inst_congr (ConversionKeys.key hb).property.2 .refl).trans
    (step.trans (ConversionKeys.key ht).property.2.sym)

private inductive Stage (δ κ : Kind) (d : List Kind) (t : Ty) : Prop where
  | start : Conv (source δ κ) t → Stage δ κ d t
  | input {w} : HasKind d w (.arr δ κ) → Conv (afterJ δ κ w) t → Stage δ κ d t
  | done {w h} : HasKind d w (.arr δ κ) → HasKind d h (.arr κ .star) →
      Conv (afterJH δ κ w h) t → Stage δ κ d t

private theorem stage {δ κ : Kind} {d : List Kind} {t : Ty}
    (chain : LookupNormalForm.Elim d (source δ κ) t) : Stage δ κ d t := by
  induction chain with
  | base => exact .start .refl
  | conv _ cv _ ih =>
    cases ih with
    | start before => exact .start (before.trans cv)
    | input kw before => exact .input kw (before.trans cv)
    | done kw kh before => exact .done kw kh (before.trans cv)
  | @inst q body x _ kx ih =>
    cases ih with
    | start same =>
      obtain ⟨rfl, parts⟩ := NormalInversion.all_parts same
      have cv := Rigid.raw_sub parts (oneSub x)
      change Conv (afterJ δ κ x) _ at cv
      exact .input kx cv
    | @input w kw same =>
      obtain ⟨rfl, parts⟩ := NormalInversion.all_parts same
      have cv := Rigid.raw_sub parts (oneSub x)
      change Conv (afterJH δ κ w x) _ at cv
      exact .done kw kx cv
    | done _ _ bad => exact (NormalInversion.arrow_not_all bad).elim

private theorem shifted_drop (h v : Ty) :
    ((h.rename Nat.succ).rename (upRen Nat.succ)).subst (oneSub v) =
      h.rename Nat.succ := by
  have same : (h.rename Nat.succ).rename (upRen Nat.succ) =
      (h.rename Nat.succ).rename Nat.succ := by
    rw [tyRR, tyRR]
    congr 2
  rw [same, StateTransition.drop_rename]

private def twoSub (w h : Ty) : Nat → Ty
  | 0 => h
  | 1 => w
  | n + 2 => .var n

private theorem compose_sub (w h : Ty) :
    (fun i => (liftSub (oneSub w) i).subst (oneSub h)) = twoSub w h := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => exact StateTransition.drop_rename w h
    | succ i => rfl

/-- An unrestricted arrow convertible to a proper F₁ endpoint has two first-order components. -/
theorem arrow_parts_f1 {d : List Kind} {a b c : Ty}
    (hc : F1.HasKind d c .star) (cv : Conv (.arr a b) c) :
    ∃ x y, F1.HasKind d x .star ∧ F1.HasKind d y .star ∧
      Conv a x ∧ Conv b y := by
  let nk := ConversionKeys.key (F1.Embedding.hasKind_embed hc)
  have nkf : F1.HasKind d nk.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 hc)).2
  obtain ⟨z, l, r⟩ := convJoin (cv.trans nk.property.2)
  obtain ⟨x, y, root, lx, ly⟩ := TraceLowering.star_arrow l
  have same := ConversionNormal.normalStarEq nk.property.1 r
  have nEq : nk.val = .arr x y := same.symm.trans root
  have kindArr : F1.HasKind d (.arr x y) .star := nEq ▸ nkf
  cases kindArr with
  | arr hx hy => exact ⟨x, y, hx, hy, starToConv lx, starToConv ly⟩

private theorem all_parts_f1 {d : List Kind} {k : Kind} {a c : Ty}
    (hc : F1.HasKind d c .star) (cv : Conv (.all k a) c) :
    ∃ b, F1.HasKind (k :: d) b .star ∧ Conv a b ∧
      Conv c (.all k b) := by
  let nk := ConversionKeys.key (F1.Embedding.hasKind_embed hc)
  have nkf : F1.HasKind d nk.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 hc)).2
  obtain ⟨z, l, r⟩ := convJoin (cv.trans nk.property.2)
  obtain ⟨b, root, body⟩ := TraceLowering.star_all l
  have same := ConversionNormal.normalStarEq nk.property.1 r
  have nEq : nk.val = .all k b := same.symm.trans root
  have kindAll : F1.HasKind d (.all k b) .star := nEq ▸ nkf
  cases kindAll with
  | all hb => exact ⟨b, hb, starToConv body, nEq.symm ▸ nk.property.2⟩

private theorem after_request (δ κ : Kind) (w h : Ty) :
    Conv (afterJH δ κ w h)
      (request δ κ (.app (h.rename Nat.succ) (.var 0))
        (.app (w.rename Nat.succ) (.var 0))) := by
  change Conv
    (((sourceInner δ κ).subst (liftSub (oneSub w))).subst (oneSub h))
    (request δ κ (.app (h.rename Nat.succ) (.var 0))
      (.app (w.rename Nat.succ) (.var 0)))
  rw [tySS, compose_sub]
  dsimp [sourceInner, request, instantiate, Ty.subst, Ty.rename, liftSub,
    twoSub, upRen]
  have sh := shifted_drop h (.app (w.rename Nat.succ) (.var 0))
  have sh' : Ty.subst
      (fun x => match x with
        | 0 => (w.rename Nat.succ).app (.var 0)
        | n + 1 => .var n)
      (Ty.rename (upRen Nat.succ) (Ty.rename Nat.succ h)) = h.rename Nat.succ := by
    change Ty.subst (oneSub (.app (w.rename Nat.succ) (.var 0)))
      ((h.rename Nat.succ).rename (upRen Nat.succ)) = h.rename Nat.succ
    exact sh
  apply Conv.arr .refl
  apply Conv.all
  apply Conv.app
  · exact Eq.mp
      (congrArg (fun x => Conv (h.rename Nat.succ) x) sh'.symm)
      (Conv.refl : Conv (h.rename Nat.succ) (h.rename Nat.succ))
  · exact .refl

private theorem recover [F1.FirstKind δ] [F1.FirstKind κ]
    {ds : List Kind} {c w h : Ty} (first : F1.FirstContext ds)
    (kc : F1.HasKind ds c .star)
    (kw : HasKind ds w (.arr δ κ))
    (cv : Conv (afterJH δ κ w h) c) :
    ∃ b v, F1.FirstContext ds ∧ F1.HasKind (κ :: ds) b .star ∧
      F1.HasKind (δ :: ds) v κ ∧ Conv (request δ κ b v) c := by
  let b0 : Ty := .app (h.rename Nat.succ) (.var 0)
  let v0 : Ty := .app (w.rename Nat.succ) (.var 0)
  have kw' : HasKind (δ :: ds) (w.rename Nat.succ) (.arr δ κ) := by
    exact ProducersSyntax.omega_rename kw (fun {_ _} look => look)
  have kv0 : HasKind (δ :: ds) v0 κ := by
    exact .app kw' (.var rfl)
  have sourceCv : Conv (request δ κ b0 v0) c :=
    (after_request δ κ w h).sym.trans cv
  obtain ⟨x, y, kx, ky, dom, cod⟩ := arrow_parts_f1 kc sourceCv
  obtain ⟨b, hb, b0b, xall⟩ := all_parts_f1 kx dom
  obtain ⟨r, hr, c0r, yall⟩ := all_parts_f1 ky cod
  have domainAll : Conv (.all κ b0) (.all κ b) := dom.trans xall
  have bconv : Conv b0 b := (NormalInversion.all_parts domainAll).2
  have resultAll : Conv (.all δ (instantiate (b0.rename (upRen Nat.succ)) v0))
      (.all δ r) := cod.trans yall
  have resultConv : Conv (instantiate (b0.rename (upRen Nat.succ)) v0) r :=
    (NormalInversion.all_parts resultAll).2
  have bshift : Conv (b0.rename (upRen Nat.succ))
      (b.rename (upRen Nat.succ)) :=
    ConversionNormal.convRename bconv (upRen Nat.succ)
  have instConv : Conv
      (instantiate (b0.rename (upRen Nat.succ)) v0)
      (instantiate (b.rename (upRen Nat.succ)) v0) :=
    LocalKinding.inst_congr bshift .refl
  have hbshift := shifted_body (δ := δ) hb
  obtain ⟨v, hv, replace⟩ := one_input_for_all_observations
    (d := δ :: ds) (k := κ) (first := ⟨inferInstance, first⟩) kv0
  have resultReplace := replace hbshift hr (instConv.sym.trans resultConv)
  have newToOld : Conv (instantiate (b.rename (upRen Nat.succ)) v)
      (instantiate (b0.rename (upRen Nat.succ)) v0) := by
    exact (F1.Embedding.conv_embed resultReplace).trans resultConv.sym
  have reqConv : Conv (request δ κ b v) (request δ κ b0 v0) := by
    exact .arr (.all bconv.sym) (.all newToOld)
  exact ⟨b, v, first, hb, hv, reqConv.trans sourceCv⟩

/-- Every closed F₁ endpoint of a lookup at the dependent source exposes one
first-order body `b` and one first-order input `v` in a finite first-order
prefix.  The reconstructed request converts back to the original endpoint. -/
theorem extract [F1.FirstKind δ] [F1.FirstKind κ]
    (t : Ty) (kt : F1.HasKind [] t .star)
    (use : HasType [] [source δ κ] (.var 0) t) :
    ∃ ds b v, F1.FirstContext ds ∧
      F1.HasKind (κ :: ds) b .star ∧
      F1.HasKind (δ :: ds) v κ ∧
      Conv (OpenObservations.quantify ds (request δ κ b v)) t := by
  obtain ⟨ds, c, first, kc, noAll, opened, back⟩ :=
    QuantifiedClients.open_request
      (LocalKinding.proper (source_identity δ κ)) kt use
  cases LookupNormalForm.of_hasType opened rfl (by rfl) with
  | gen _ cv _ => exact (noAll _ _ cv).elim
  | elim chain =>
    cases stage chain with
    | start cv => exact (noAll _ _ cv).elim
    | input _ cv => exact (noAll _ _ cv).elim
    | done kw _ cv =>
      obtain ⟨b, v, first, hb, hv, reqcv⟩ := recover first kc kw cv
      exact ⟨ds, b, v, first, hb, hv, (OpenObservations.quantify_conv ds reqcv).trans back⟩

end FrontierResearch.Lowering.DependentExtraction
