import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.OpenObservations

/-! One first-order selector joins finitely many clients of a polymorphic
argument. The same projection chooses a template in the argument and the
result. The supplier is the raw identity at every stage. -/
namespace FrontierResearch.Lowering.QuantifiedDomain

open Problem5 Problem5.Omega ConversionCore GenericInterfaceSelectors FiniteClients

def requestType (k : Kind) (b v : Ty) : Ty :=
  .arr (.all k b) (instantiate b v)

def highSource (k : Kind) (v : Ty) : Ty :=
  .all (.arr k .star) (.arr (.all k (.app (.var 1) (.var 0))) (.app (.var 0) v))

/-- In the body of the domain, index zero is G and index one is the selector. -/
def rowBody (rows : Fin n → Ty) : Ty := applyVector (.var 1) rows

def sharedScheme (k : Kind) (v : Ty) (rows : Fin n → Ty) : Ty :=
  .all (arrows n .star) (requestType k (rowBody rows) v)

variable {n : Nat} {rows : Fin n → Ty}

private theorem request_kind [F1.FirstKind k] (hb : F1.HasKind (k :: d) b .star)
    (hv : F1.HasKind d v k) : F1.HasKind d (requestType k b v) .star :=
  .arr (.all hb) (F1.Boundary.kind_instantiate hb hv)

private theorem row_kind [F1.FirstKind k] (hs : ∀ i, F1.HasKind [k] (rows i) .star) :
    F1.HasKind [k, arrows n .star] (rowBody (n := n) rows) .star := by
  apply apply_kind (args := List.ofFn rows) (by simpa using
    (F1.HasKind.var (i := 1) (d := [k, arrows n .star]) (k := arrows n .star) rfl))
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  rw [← tyIdentity (rows i)]
  apply F1.Boundary.kind_subst (hs i)
  intro j q hj hq
  cases j with
  | zero => exact .var hj
  | succ j => simp at hj

/-- The identity supplies the actual high scheme by instantiating its argument at V. -/
theorem high_identity (hv : HasKind [] v k) : HasType [] [] Term.identity (highSource k v) := by
  have dom : HasKind [.arr k .star] (.all k (.app (.var 1) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  exact .gen (.lam dom (.inst (.var rfl dom) (ProducersSyntax.omega_closed hv)))

/-- Every chosen template is an actual Fω lookup at the same source declaration. -/
theorem high_request [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (hb : F1.HasKind (k :: d) b .star) : HasType d [highSource k v] (.var 0) (requestType k b v) := by
  have kh := ProducersSyntax.omega_closed (d := d) (LocalKinding.proper (high_identity (F1.Embedding.hasKind_embed hv)))
  have op := HasKind.abs (F1.Embedding.hasKind_embed hb)
  have src := HasType.inst (HasType.var (i := 0) (g := [highSource k v]) rfl kh) op
  apply HasType.conv src _ (F1.Embedding.hasKind_embed (request_kind hb (Shared.closed_kind hv)))
  change Conv (.arr (.all k (.app ((Ty.abs k b).rename Nat.succ) (.var 0)))
    (.app (.abs k b) (v.subst (oneSub (.abs k b))))) (requestType k b v)
  rw [Shared.closed_sub hv]
  apply Conv.arr _ .beta
  apply Conv.all
  change Conv (.app (.abs k (b.rename (upRen Nat.succ))) (.var 0)) b
  simpa only [PointwiseCarrier.instantiate_fresh] using
    (Conv.beta (k := k) (b := b.rename (upRen Nat.succ)) (a := .var 0))

private theorem low_identity [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (hs : ∀ i, F1.HasKind [k] (rows i) .star) :
    F1.HasType [] [] Term.identity (sharedScheme k v rows) := by
  have dom := F1.HasKind.all (row_kind hs)
  exact .gen (.lam dom (.inst (.var rfl dom) (Shared.closed_kind hv)))

private theorem row_select [F1.FirstKind k] (hs : ∀ j, F1.HasKind [k] (rows j) .star)
    (i : Fin n) : Conv ((rowBody rows).subst (liftSub (oneSub (projection i)))) (rows i) := by
  have fixed (j : Fin n) :
      (rows j).subst (liftSub (oneSub (projection i))) = rows j := by
    have eq := Shared.closed_omega_sub (HasKind.abs (F1.Embedding.hasKind_embed (hs j))) (oneSub (projection i))
    exact Ty.abs.inj eq |>.2
  have sh : (projection i).rename Nat.succ = projection i := by
    rw [← ConversionNormal.substVarRename]
    exact Shared.closed_sub (projection_kind (d := []) i) _
  unfold rowBody
  rw [StateTransition.vector_sub]
  change Conv (applyVector ((projection i).rename Nat.succ) _) (rows i)
  simpa only [sh, fixed] using (selects_raw i rows)

private theorem low_request [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (hs : ∀ j, F1.HasKind [k] (rows j) .star) (i : Fin n) :
    F1.HasType [] [sharedScheme k v rows] (.var 0) (requestType k (rows i) v) := by
  have kp := F1.Boundary.typing_is_proper (low_identity hv hs)
  have src := F1.HasType.inst (F1.HasType.var (i := 0) (g := [sharedScheme k v rows]) rfl kp) (projection_kind i)
  have kt := request_kind (hs i) hv
  apply F1.HasType.conv src _ kt
  apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper src) kt
  change Conv (.arr (.all k ((rowBody rows).subst (liftSub (oneSub (projection i)))))
    ((instantiate (rowBody rows) v).subst (oneSub (projection i)))) _
  rw [instSub, Shared.closed_sub hv]
  exact .arr (.all (row_select hs i)) (LocalKinding.inst_congr (row_select hs i) .refl)

/-- Any finite family of first-order templates under one binder shares one
F₁ declaration, even when the argument domain begins with a universal. -/
theorem finite [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (hs : ∀ i : Fin n, F1.HasKind [k] (rows i) .star) :
    HasType [] [] Term.identity (highSource k v) ∧
    F1.HasType [] [] Term.identity (sharedScheme k v rows) ∧
    ∀ i, HasType [] [highSource k v] (.var 0) (requestType k (rows i) v) ∧
      F1.HasType [] [sharedScheme k v rows] (.var 0) (requestType k (rows i) v) :=
  ⟨high_identity (F1.Embedding.hasKind_embed hv), low_identity hv hs,
    fun i => ⟨high_request hv (hs i), low_request hv hs i⟩⟩

private theorem request_congr (cv : Conv b c) : Conv (requestType k b v) (requestType k c v) :=
  .arr (.all cv) (LocalKinding.inst_congr cv .refl)

/-- Eliminating from the high declaration can instantiate H only once. Its
result has an arrow head, which excludes a second elimination. -/
private theorem elim_shape (hv : HasKind [] v k) (chain : LookupNormalForm.Elim d (highSource k v) t) :
    Conv (highSource k v) t ∨
      ∃ b, HasKind (k :: d) b .star ∧ Conv (requestType k b v) t := by
  induction chain with
  | base => exact .inl .refl
  | conv _ cv _ ih =>
    rcases ih with same | ⟨b, kb, before⟩
    · exact .inl (same.trans cv)
    · exact .inr ⟨b, kb, before.trans cv⟩
  | @inst q body h _ kh ih =>
    rcases ih with same | ⟨b, _, impossible⟩
    · obtain ⟨rfl, parts⟩ := NormalInversion.all_parts same
      let b := Ty.app (h.rename Nat.succ) (.var 0)
      have kb : HasKind (k :: d) b .star :=
        .app (ProducersSyntax.omega_rename kh (fun {_ _} hx => hx)) (.var rfl)
      refine Or.inr ⟨b, kb, ?_⟩
      have cv := Rigid.raw_sub parts (oneSub h)
      change Conv (.arr (.all k b) (.app h (v.subst (oneSub h)))) _ at cv
      change Conv (.arr (.all k b) (.app ((h.rename Nat.succ).subst (oneSub v)) v)) _
      rw [StateTransition.drop_rename]
      rw [Shared.closed_omega_sub hv] at cv
      exact cv
    · exact (NormalInversion.arrow_not_all impossible).elim

/-- If a template instance has a first-order result, its domain's normal
form supplies a first-order body even when its input has higher-order syntax. -/
theorem first_row (kv : HasKind d v k) (kb : HasKind (k :: d) b .star)
    (ht : F1.HasKind d t .star) (cv : Conv (requestType k b v) t) :
    ∃ row, F1.HasKind (k :: d) row .star ∧ Conv (requestType k row v) t := by
  let bn := ConversionKeys.key kb
  let rn := ConversionKeys.key (LocalKinding.kind_inst kb kv)
  have normalized := LocalKinding.key_of_normal (F1.Embedding.hasKind_embed ht)
    (.arr (.all bn.property.1) rn.property.1) (cv.sym.trans (.arr (.all bn.property.2) rn.property.2))
  have first := (F1.conv_wellKinded (ConversionReflection.key_in_f1 ht)).2
  rw [normalized] at first
  cases first with | arr dom _ =>
    cases dom with | all kind =>
      exact ⟨bn.val, kind, (request_congr bn.property.2).sym.trans cv⟩

/-- Read an F₁ template off the domain of a genuine arbitrary lookup.
The demanded type may be convertible to an arrow through any constructor
redexes. Only a leading universal on its normal form is excluded. -/
theorem extract_row [F1.FirstKind k] (hv : F1.HasKind [] v k) (ht : F1.HasKind d t .star)
    (noAll : ∀ q u, ¬ Conv (.all q u) t) (use : HasType d [highSource k v] (.var 0) t) :
    ∃ b, F1.HasKind (k :: d) b .star ∧ Conv (requestType k b v) t := by
  cases LookupNormalForm.of_hasType use rfl (by rfl) with
  | gen _ cv _ => exact (noAll _ _ cv).elim
  | elim chain =>
    rcases elim_shape (F1.Embedding.hasKind_embed hv) chain with same | ⟨b, kb, cv⟩
    · exact (noAll _ _ same).elim
    · exact first_row (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed hv)) kb ht cv

/-- For any finite family of closed first-order demands with no leading
universal after conversion, the source derivations supply the templates.
There is no assumption on the sequence of type operations in those proofs. -/
theorem finite_lookups [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (noAll : ∀ i q u, ¬ Conv (.all q u) (t i))
    (use : ∀ i, HasType [] [highSource k v] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  let rows := fun i => Classical.choose (extract_row hv (kt i) (noAll i) (use i))
  have spec (i : Fin n) := Classical.choose_spec (extract_row hv (kt i) (noAll i) (use i))
  have first (i : Fin n) : F1.HasKind [k] (rows i) .star := (spec i).1
  refine ⟨sharedScheme k v rows, low_identity hv first, ?_⟩
  intro i
  have direct := low_request hv first i
  exact .conv direct (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper direct)
    (kt i) (spec i).2) (kt i)

end FrontierResearch.Lowering.QuantifiedDomain
