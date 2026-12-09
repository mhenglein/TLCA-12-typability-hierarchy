import FrontierResearch.Lowering.FiniteReadMulti
import FrontierResearch.Lowering.TransportBoundary
import FrontierResearch.Lowering.TransportExamples

/-! The fixed reader infers the observation columns from the beta-normal
form. These declarations expose the exact interfaces of the computed example
and of the uninhabited result of ordinary instantiation. -/
namespace FrontierResearch.Lowering.TransportRead

open Problem5 Problem5.Omega LocalShared TransportShape LocalKinding
open ConversionKeys ConversionNormal FiniteClients
open TransportBoundaryMap (relabel)

def reader : Reader := ⟨FiniteReadMulti.readNormal, FiniteReadMulti.readNormal_sound⟩

def recover (h : HasKind d a .star) := reader.read (key h).val

theorem recover_conv (ha : HasKind d a .star) (hb : HasKind e b .star) (eq : Conv a b) :
    recover ha = recover hb := congrArg reader.read ((key_eq_iff ha hb).mpr eq)

theorem recover_sound (ha : HasKind d a .star) (ok : recover ha = some z) : Conv a z.source :=
  (reader.exact_source ok) ▸ (key ha).property.2

private theorem norm_body {xs : List Ty} (ns : ∀ i, BetaNormal (xs.get i)) (e : Finite.SlotExpr xs)
    (n : Nat) : BetaNormal (e.omega xs n) := by
  induction e generalizing n with
  | slot i => exact .app .var (ns i) (by intro _ _ h; cases h)
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih (n+1))

private theorem map_body {xs ys : List Ty} (f : Fin xs.length → Fin ys.length)
    (eq : ∀ i, Conv (xs.get i) (ys.get (f i))) (e : Finite.SlotExpr xs) (n : Nat) :
    Conv (e.omega xs n) ((relabel f e).omega ys n) := by
  induction e generalizing n with
  | slot i => exact .app .refl (eq i)
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih (n+1))

theorem normal_scheme (z : Spec) : ∃ w : Spec, Conv z.source w.source ∧ BetaNormal w.source := by
  let nf := fun i => key (F1.Embedding.hasKind_embed (z.kind i))
  let ys := List.ofFn (fun i => (nf i).val)
  let f (i : Fin z.inputs.length) : Fin ys.length := ⟨i.val, by simp [ys]⟩
  let back (j : Fin ys.length) : Fin z.inputs.length := ⟨j.val, by simpa [ys] using j.isLt⟩
  have get (j : Fin ys.length) : ys.get j = (nf (back j)).val := by simp [ys, back]
  let w : Spec := ⟨ys, fun j => (get j).symm ▸ (F1.conv_wellKinded (ConversionReflection.key_in_f1 (z.kind (back j)))).2,
    relabel f z.body⟩
  refine ⟨w, .all (map_body f ?_ z.body 0), .all (norm_body ?_ w.body 0)⟩
  · intro i
    rw [get]
    exact (nf i).property.2
  · intro j
    change BetaNormal (ys.get j)
    rw [get]
    exact (nf (back j)).property.1

/-- Exact scope of type recovery, including a non-normal input and a source
scheme originally written with redundant or unused columns. -/
theorem recover_iff (ha : HasKind d a .star) :
    (recover ha).isSome = true ↔ ∃ z : Spec, Conv a z.source := by
  constructor
  · intro someValue
    cases hz : recover ha with
    | none => simp [hz] at someValue
    | some z => exact ⟨z, recover_sound ha hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w, eq, hn⟩ := normal_scheme z
    unfold recover
    rw [key_of_normal ha hn (hz.trans eq)]
    exact FiniteReadMulti.readNormal_spec_some w

abbrev targetS := Ty.all .star (.all .star (.arr (.var 0) (.arr (.var 1) (.var 0))))

theorem reads_k : (reader.read TransportExamples.s).map Spec.target = some targetS := rfl

theorem read_s (h : HasKind d TransportExamples.s .star) : translate reader h = targetS := by
  unfold translate
  rw [key_of_normal _ ((isNormal_iff _).mp (by rfl : isNormal TransportExamples.s = true)) .refl]
  rfl

private def aliasScheme := Ty.all Finite.highKind (.arr (.app (.var 0) Conversion.expanded) (.app (.var 0) Conversion.identity))

private theorem aliasKind : HasKind [] aliasScheme .star :=
  .all (.arr (.app (.var rfl) (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed Conversion.expanded_kind)))
    (.app (.var rfl) (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed Conversion.identity_kind))))

/-- A syntactically expanded unary identity and its contracted version
yield the identical declaration and just one ordinary variable. -/
theorem real_alias : ∃ z, recover aliasKind = some z ∧ z.inputs = [Conversion.identity] := by
  let hId : HasKind [Finite.highKind] (.app (.var 0) Conversion.identity) .star :=
    .app (.var rfl) (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed Conversion.identity_kind))
  let hNF := HasKind.all (HasKind.arr hId hId)
  rw [recover_conv aliasKind hNF (.all (.arr (.app .refl (F1.Embedding.conv_embed Conversion.convertible_arguments).sym) .refl))]
  unfold recover
  rw [key_of_normal _ ((isNormal_iff _).mp rfl) .refl]
  exact ⟨_, rfl, rfl⟩

/-- A closed Fω typing of identity whose computed F₁ type is uninhabited.
Changing the declaration still types that same identity at the desired result. -/
theorem impossible_interface :
    HasType [] [] Term.identity (.arr TransportBoundary.domain TransportBoundary.range) ∧
    (∀ m, ¬ F1.HasType [] [] m (translate reader (proper TransportBoundary.trace.typing))) ∧
    F1.HasType [] [] Term.identity (.arr TransportBoundary.targetRange TransportBoundary.targetRange) := by
  have read : (reader.read TransportBoundary.range).map Spec.target = some TransportBoundary.targetRange := rfl
  cases hit : reader.read TransportBoundary.range with
  | none => simp [hit] at read
  | some z =>
    have eq : z.target = TransportBoundary.targetRange := by simpa [hit] using read
    have fail := TransportBoundary.no_translated_inhabitant reader (by rfl) hit eq
    exact ⟨fail.1, fail.2, TransportBoundary.retype_domain⟩

theorem rejects_identity_trace (I : TransportTrace.Introduction) :
    TransportTrace.accepts reader I TransportBoundary.trace = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact impossible_interface.2.1 Term.identity (TransportTrace.lower reader I TransportBoundary.trace yes (by simp))

/-- Unbounded intact transport, with its exact shared input declaration.
Both occurrences of f p are at the same translated source type. -/
theorem carried_at (I : TransportTrace.Introduction) (n : Nat) :
    let m := TransportExamples.repeatedTerm n (.app (.var 0) (.var 1))
    HasType [] [] (.lam (.lam (.app m m))) (.arr TransportExamples.s (.arr TransportExamples.carrier TransportExamples.result)) ∧
    F1.HasType [] [] (.lam (.lam (.app m m))) (.arr targetS (.arr (.arr targetS targetS) TransportExamples.result)) := by
  have h := TransportTrace.lower reader I (TransportExamples.carried n)
    (TransportExamples.accepts_carried reader I n (by rfl)) (by simp)
  have eq : translate reader (proper (TransportExamples.carried n).typing) =
      .arr targetS (.arr (.arr targetS targetS) TransportExamples.result) := by
    unfold translate
    rw [key_of_normal _ ((isNormal_iff _).mp (by rfl :
      isNormal (.arr TransportExamples.s (.arr TransportExamples.carrier TransportExamples.result)) = true)) .refl]
    rfl
  exact ⟨(TransportExamples.carried n).typing, eq ▸ h⟩

end FrontierResearch.Lowering.TransportRead
