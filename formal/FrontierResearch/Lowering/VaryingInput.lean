import FrontierResearch.Lowering.QuantifiedClients

/-! A source argument of first-order kind may have higher-order syntax.
A first-order variable with a quantified input can still recover the exact
first-order result without reusing that particular constructor in F₁. -/
namespace FrontierResearch.Lowering.VaryingInput

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open QuantifiedDomain FiniteClients

/-- The fresh input is bound outside the parameter H. -/
def source (k : Kind) : Ty := .all k (highSource k (.var 1))

/-- B is written with G at index zero. Inserting V keeps G local to B. -/
def template (k : Kind) (b : Ty) : Ty :=
  .all k (requestType k (b.rename (upRen Nat.succ)) (.var 0))

private theorem shifted_body (kb : F1.HasKind (k :: d) b .star) :
    F1.HasKind (k :: q :: d) (b.rename (upRen Nat.succ)) .star := by
  apply F1.Boundary.kind_rename kb
  intro i j lookup
  cases i <;> exact lookup

theorem template_kind [F1.FirstKind k] (kb : F1.HasKind (k :: d) b .star) :
    F1.HasKind d (template k b) .star :=
  let body := shifted_body (q := k) kb
  .all (.arr (.all body) (F1.Boundary.kind_instantiate body (.var rfl)))

/-- When V is supplied, both appearances of B have their original scope. -/
theorem instantiate_template (b w : Ty) :
    instantiate (requestType k (b.rename (upRen Nat.succ)) (.var 0)) w = requestType k b w := by
  have keep : (b.rename (upRen Nat.succ)).subst (liftSub (oneSub w)) = b := by
    rw [tySR]
    apply Eq.trans _ (tyIdentity b)
    apply congrArg (fun s => b.subst s)
    funext i
    cases i <;> rfl
  change Ty.arr (.all k _) ((instantiate (b.rename (upRen Nat.succ)) (.var 0)).subst (oneSub w)) = _
  rw [instSub, keep]
  exact congrArg (fun x => Ty.arr (.all k x) (instantiate b w)) keep

/-- A single variable lookup at an unrestricted input can be replayed in
F₁ whenever its domain body and its final result are first-order. -/
theorem exact_instance [F1.FirstKind k] (ctx : F1.FirstContext d)
    (kb : F1.HasKind (k :: d) b .star) (kw : HasKind d w k)
    (kt : F1.HasKind d t .star) (cv : Conv (requestType k b w) t) :
    F1.HasType d [template k b] (.var 0) t := by
  have kp := template_kind kb
  have raw := HasType.inst (HasType.var (i := 0) (g := [template k b]) rfl
    (F1.Embedding.hasKind_embed kp)) kw
  rw [instantiate_template] at raw
  exact (ExactLookup.variable_iff (i := 0) ctx rfl kp kt).mp
    (.conv raw cv (F1.Embedding.hasKind_embed kt))

theorem source_identity (k : Kind) : HasType [] [] Term.identity (source k) := by
  have dom : HasKind [.arr k .star, k] (.all k (.app (.var 1) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  exact .gen (.gen (.lam dom (.inst (.var rfl dom) (HasKind.var (i := 1) rfl))))

/-- Source lookup at any Ω input, in a context with any first-order template. -/
theorem source_instance [F1.FirstKind k] (kw : HasKind d w k) (kb : F1.HasKind (k :: d) b .star) :
    HasType d [source k] (.var 0) (requestType k b w) := by
  have ka := ProducersSyntax.omega_closed (d := d) (LocalKinding.proper (source_identity k))
  have first := HasType.inst (HasType.var (i := 0) (g := [source k]) rfl ka) kw
  have h := HasType.inst first (HasKind.abs (F1.Embedding.hasKind_embed kb))
  have kd := F1.Embedding.hasKind_embed kb
  apply HasType.conv h _ (.arr (.all kd) (LocalKinding.kind_inst kd kw))
  change Conv (.arr (.all k (.app (.abs k (b.rename (upRen Nat.succ))) (.var 0)))
    (.app (.abs k b) ((w.rename Nat.succ).subst (oneSub (.abs k b))))) _
  rw [StateTransition.drop_rename]
  apply Conv.arr _ .beta
  apply Conv.all
  simpa only [PointwiseCarrier.instantiate_fresh] using
    (Conv.beta (k := k) (b := b.rename (upRen Nat.succ)) (a := .var 0))

private inductive Stage (d : List Kind) (k : Kind) (t : Ty) : Prop where
  | start : Conv (source k) t → Stage d k t
  | input {w} : HasKind d w k → Conv (highSource k (w.rename Nat.succ)) t → Stage d k t
  | done {w b} : HasKind d w k → HasKind (k :: d) b .star → Conv (requestType k b w) t → Stage d k t

private theorem stage (chain : LookupNormalForm.Elim d (source k) t) : Stage d k t := by
  induction chain with
  | base => exact .start .refl
  | conv _ cv _ ih => cases ih with
    | start before => exact .start (before.trans cv)
    | input kw before => exact .input kw (before.trans cv)
    | done kw kb before => exact .done kw kb (before.trans cv)
  | @inst q body x _ kx ih =>
    cases ih with
    | start same =>
      obtain ⟨rfl, parts⟩ := NormalInversion.all_parts same
      exact .input kx (Rigid.raw_sub parts (oneSub x))
    | @input w kw same =>
      obtain ⟨rfl, parts⟩ := NormalInversion.all_parts same
      let b := Ty.app (x.rename Nat.succ) (.var 0)
      have kb : HasKind (k :: d) b .star :=
        .app (ProducersSyntax.omega_rename kx (fun {_ _} h => h)) (.var rfl)
      refine .done kw kb ?_
      have cv := Rigid.raw_sub parts (oneSub x)
      change Conv (.arr (.all k b) (.app x ((w.rename Nat.succ).subst (oneSub x)))) _ at cv
      change Conv (.arr (.all k b) (.app ((x.rename Nat.succ).subst (oneSub w)) w)) _
      rw [StateTransition.drop_rename]
      rwa [StateTransition.drop_rename] at cv
    | done _ _ bad => exact (NormalInversion.arrow_not_all bad).elim

private structure Client (k : Kind) (t : Ty) where
  ds : List Kind
  row : Ty
  input : Ty
  result : Ty
  first : F1.FirstContext ds
  rowKind : F1.HasKind (k :: ds) row .star
  inputKind : HasKind ds input k
  resultKind : F1.HasKind ds result .star
  instanceConv : Conv (requestType k row input) result
  closeConv : Conv (OpenObservations.quantify ds result) t

private theorem read_client [F1.FirstKind k] (kt : F1.HasKind [] t .star)
    (use : HasType [] [source k] (.var 0) t) : Nonempty (Client k t) := by
  obtain ⟨ds, c, first, kc, noAll, h, back⟩ :=
    QuantifiedClients.open_request (LocalKinding.proper (source_identity k)) kt use
  cases LookupNormalForm.of_hasType h rfl (by rfl) with
  | gen _ cv _ => exact (noAll _ _ cv).elim
  | elim chain =>
    cases stage chain with
    | start cv => exact (noAll _ _ cv).elim
    | input _ cv => exact (noAll _ _ cv).elim
    | @done w _ kw kb cv =>
      obtain ⟨row, kr, rowCv⟩ := first_row kw kb kc cv
      exact ⟨⟨ds, row, w, c, first, kr, kw, kc, rowCv, back⟩⟩

/-- All closed first-order requests at the variable-input source, including
those obtained with inputs that cannot themselves be kinded in F₁. -/
theorem all_finite [F1.FirstKind k] (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [source k] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  let c i := Classical.choice (read_client (kt i) (use i))
  let ds i := k :: (c i).ds
  let b i := (c i).row.rename (upRen Nat.succ)
  obtain ⟨p, prod, h⟩ := QuantifiedClients.join_rows ds b (fun _ => .var 0)
    (fun i => ⟨inferInstance, (c i).first⟩) (fun i => shifted_body (c i).rowKind)
    (fun _ => F1.HasKind.var (i := 0) rfl)
  have kp := F1.Boundary.typing_is_proper prod
  refine ⟨p, prod, ?_⟩
  intro i
  have closed : HasType [] [p] (.var 0) (OpenObservations.quantify (c i).ds (template k (c i).row)) :=
    F1.Embedding.hasType_embed (h i)
  have templ := QuantifiedClients.open_at (F1.Embedding.hasKind_embed kp) closed
  have applied := HasType.inst templ (c i).inputKind
  rw [instantiate_template] at applied
  have omegaUse := HasType.conv applied (c i).instanceConv (F1.Embedding.hasKind_embed (c i).resultKind)
  have firstUse := (ExactLookup.variable_iff (i := 0) (c i).first rfl (Shared.closed_kind kp) (c i).resultKind).mp omegaUse
  have result := QuantifiedClients.close_lookup (c i).first kp firstUse
  exact .conv result (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper result)
    (kt i) (c i).closeConv) (kt i)

/-- A fixed closed input needs only its unrestricted kind. Specializing the
outer quantifier transfers every client to the variable-input theorem. -/
theorem fixed_omega_input [F1.FirstKind k] (kv : HasKind [] v k)
    (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [highSource k v] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  have ka := LocalKinding.proper (source_identity k)
  have pick := HasType.inst (HasType.var (i := 0) (g := [source k]) rfl ka) kv
  change HasType [] [source k] (.var 0) (highSource k (v.rename Nat.succ)) at pick
  rw [← ConversionNormal.substVarRename, Shared.closed_omega_sub kv] at pick
  exact all_finite t kt (fun i => OpenObservations.replace_from_closed ka pick (use i))

end FrontierResearch.Lowering.VaryingInput
