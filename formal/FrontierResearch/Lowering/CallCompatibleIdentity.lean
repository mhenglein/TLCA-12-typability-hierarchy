import FrontierResearch.Lowering.FiniteIdentity
import FrontierResearch.Lowering.CriticalDemands
import FrontierResearch.Lowering.TransportBoundaryMap

/-! A declaration of the identity can retain any one of its closed first-order
types and act on every actual argument at its exact type. -/
namespace FrontierResearch.Lowering.CallCompatibleIdentity

open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations
open BinderMaps SimultaneousInputs SubjectPreservation CriticalDemands

/-- In each use, the function may have an arbitrary term and the argument an
open or polymorphic type. The declaration p is fixed across all uses. -/
def Calls (p : Ty) : Prop :=
  ∀ {d g f v t}, F1.HasType d g f p → F1.HasType d g v t → F1.HasType d g (.app f v) t

/-- Replace the sole variable of a closed lookup by any term at its
declaration. Both the ambient kind context and term context can change. -/
theorem use_at (use : Serves p b) (head : F1.HasType d g f p) : F1.HasType d g f b := by
  have lifted := F1Abstraction.type_subst (e := d) (s := Ty.var) use (by simp)
  simp only [List.map_cons, List.map_nil, tyIdentity] at lifted
  have wf : WellFormed d [p] := by simpa [WellFormed] using F1.Boundary.typing_is_proper head
  apply typing_subst lifted wf (s := fun _ => f)
  intro i a look
  cases i with
  | zero => cases look; exact head
  | succ i => simp at look

private theorem fillers (ks : List Kind) (first : F1.FirstContext ks) :
    FirstArguments d ks (ks.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    exact .cons (LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) first.1)
      (ih first.2)

private theorem prefix_tail (xs : List Ty) (j : Nat) : prefixSub xs (xs.length + j) = .var j := by
  induction xs with
  | nil => simp [prefixSub]
  | cons _ xs ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem outer_index (n : Nat) (r : Nat → Nat) : liftRenN n r n = n + r 0 := by
  induction n with
  | zero => simp [liftRenN]
  | succ n ih => simp [liftRenN, upRen, ih, Nat.succ_add]

/-- A generic request using exactly the argument and result binders of
the existing identity typing, with a fresh type X independent of them all. -/
private def callType (as rs : List Kind) : Ty :=
  .all .star (.arr (quantify as (.var as.length)) (quantify rs (.var rs.length)))

private theorem call_row (as rs : List Kind) (first : F1.FirstContext as) :
    Nonempty (DirectFamilyRows.Row as rs (callType as rs)) := by
  let xs := as.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)
  refine ⟨⟨[.star], .var as.length, xs, ⟨inferInstance, trivial⟩, .var (by simp),
    fillers as first, ?_⟩⟩
  have h : (shiftPast as rs (.var as.length)).subst (prefixSub xs) = .var rs.length := by
    change prefixSub xs (liftRenN as.length (fun j => rs.length + j) as.length) = _
    rw [outer_index, Nat.add_zero]
    simpa [xs] using prefix_tail xs rs.length
  simp only [resultBody, h, quantify, callType]
  exact .refl

private theorem instantiate_atom (qs : List Kind) (t : Ty) :
    instantiate (quantify qs (.var qs.length)) t = quantify qs (renameDepth qs.length t) := by
  unfold instantiate
  rw [IdentityDomain.quantify_subst]
  congr 1
  change liftSubN qs.length (FiniteClients.oneSub t) qs.length = _
  have atZero := liftSubN_at qs.length (FiniteClients.oneSub t) 0
  rw [Nat.add_zero] at atZero
  exact atZero

private theorem close_prefix (qs : List Kind) (first : F1.FirstContext qs)
    (h : F1.HasType (qs ++ d) (g.map (renameDepth qs.length)) m b) :
    F1.HasType d g m (quantify qs b) := by
  induction qs generalizing b with
  | nil => simpa [quantify, renameDepth] using h
  | cons q qs ih =>
    letI : F1.FirstKind q := first.1
    apply ih first.2 (b := .all q b)
    apply F1.HasType.gen
    simpa [List.map_map, Function.comp_def, renameDepth] using h

private theorem raise_typing (qs : List Kind) (h : F1.HasType d g v t) :
    F1.HasType (qs ++ d) (g.map (renameDepth qs.length)) v (renameDepth qs.length t) := by
  have raised := TransportBoundaryMap.rename_typing h (e := qs ++ d)
    (r := fun j => qs.length + j) (by intro i k hi; simpa [List.getElem?_append, Nat.not_lt.mpr (Nat.le_add_right ..)] using hi)
  have eq : renameDepth qs.length = fun t => t.rename (fun j => qs.length + j) :=
    funext (shift_eq _)
  simpa only [eq] using raised

private theorem drop_prefix (qs : List Kind) (first : F1.FirstContext qs) (kt : F1.HasKind d t .star)
    (h : F1.HasType d g m (quantify qs (renameDepth qs.length t))) : F1.HasType d g m t := by
  let xs := qs.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)
  have kind : F1.HasKind (qs ++ d) (renameDepth qs.length t) .star := by
    rw [shift_eq]
    exact F1.Boundary.kind_rename kt (by intro i k hi; simpa [List.getElem?_append, Nat.not_lt.mpr (Nat.le_add_right ..)] using hi)
  have raw := VectorFamilies.specialize_prefix_dep (xs := xs) first (fillers _ first) kind h
  rw [shift_eq, tySR] at raw
  have tail : (fun j => prefixSub xs (qs.length + j)) = Ty.var := by
    funext j
    simpa [xs] using prefix_tail xs j
  rwa [tail, tyIdentity] at raw

private theorem calls_of_row (as rs : List Kind) (firstA : F1.FirstContext as)
    (firstR : F1.FirstContext rs) (use : Serves p (callType as rs)) : Calls p := by
  intro d g f v t head arg
  have kt := F1.Boundary.typing_is_proper arg
  have read := F1.HasType.inst (use_at use head) kt
  change F1.HasType d g f (.arr (instantiate (quantify as (.var as.length)) t)
    (instantiate (quantify rs (.var rs.length)) t)) at read
  rw [instantiate_atom, instantiate_atom] at read
  exact drop_prefix rs firstR kt (.app read (close_prefix as firstA (raise_typing as arg)))

/-- For every closed F₁ type b of the raw identity, choose one closed p
that supplies b bare and supports every actual identity call. -/
theorem one_bare (src : F1.HasType [] [] Term.identity b) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ Serves p b ∧ Calls p := by
  let kb := F1.Boundary.typing_is_proper src
  obtain ⟨outer, as, rs, body, vs, _, values, shape⟩ :=
    IdentityDirectForm.from_identity (F1.Embedding.hasType_embed src)
  have k := F1.Embedding.hasKind_embed kb
  obtain ⟨firstA, firstR, original⟩ :=
    DirectFamilyRows.from_lookup k shape values (HasType.var (i := 0) rfl k) kb
  let target (i : Fin 2) := if i = 0 then b else callType as rs
  have rows (i : Fin 2) : Nonempty (DirectFamilyRows.Row as rs (target i)) := by
    by_cases h : i = 0
    · simpa [target, h] using original
    · simpa [target, h] using call_row as rs firstA
  let row i := Classical.choice (rows i)
  obtain ⟨p, identity, uses⟩ := VectorFamilies.join_rows as rs firstA firstR
    (fun i => (row i).context) (fun i => (row i).body) (fun i => (row i).inputs)
    (fun i => (row i).first) (fun i => (row i).bodyKind) (fun i => (row i).inputKinds)
  have kind (i : Fin 2) : F1.HasKind [] (target i) .star := by
    by_cases h : i = 0
    · simpa [target, h] using kb
    · simp only [target, if_neg h, callType]
      exact .all (.arr (quant_kind firstA (.var (by simp))) (quant_kind firstR (.var (by simp))))
  have read (i : Fin 2) : Serves p (target i) :=
    .conv (uses i) (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper (uses i))
      (kind i) (row i).endpoint) (kind i)
  exact ⟨p, identity, by simpa [target] using read 0,
    calls_of_row as rs firstA firstR (by simpa [target] using read 1)⟩

/-- Finite bare requests at one Fω source may be joined while leaving
the actual calls entirely unrestricted. -/
theorem finite_bare (src : HasType [] [] Term.identity a) (b : Fin n → Ty)
    (kb : ∀ i, F1.HasKind [] (b i) .star) (look : ∀ i, HasType [] [a] (.var 0) (b i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ (∀ i, Serves p (b i)) ∧ Calls p := by
  obtain ⟨q, source, uses⟩ := FiniteIdentity.all_finite src b kb look
  obtain ⟨p, identity, read, calls⟩ := one_bare source
  exact ⟨p, identity, fun i => use_at (uses i) read, calls⟩

end FrontierResearch.Lowering.CallCompatibleIdentity
