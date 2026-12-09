import FrontierResearch.Lowering.TransportShape

/-! Read the target type of every observed output with the same translation
used on function domains and results. A row may itself be a finite scheme. -/
namespace FrontierResearch.Lowering.TransportColumns

open Problem5 Problem5.Omega LocalKinding LocalProjection
open TransportShape LocalShared FiniteClients LocalColumns
open ProducersSyntax (omega_rename)
open ConversionKeys

private theorem translate_lift (R : Reader) (h : HasKind d t k) (n : Nat) :
    translate R (lift_kind h n) = renameDepth n (translate R h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change translate R (omega_rename (lift_kind h n) (e := .star :: under d n)
      (r := Nat.succ) (fun {_ _} hv => hv)) = _
    rw [translate_rename R (lift_kind h n) (r := Nat.succ) (l := Nat.pred)
      (e := .star :: under d n) (fun {_ _} hv => hv) (fun _ => rfl), ih]
    rfl

private theorem translate_fill (R : Reader) {slots : List Ty} (v : Fin slots.length → Ty)
    (hv : ∀ i, HasKind d (v i) .star) (n : Nat) (e : Finite.SlotExpr slots) :
    translate R (filled_kind v hv n e) = fill (atIndex (fun i => translate R (hv i))) n e := by
  induction e generalizing n with
  | slot i =>
    let w := atIndex v i.val
    have hw : HasKind d w .star := by dsimp only [w]; rw [atIndex_eq v i]; exact hv i
    change translate R (lift_kind hw n) = renameDepth n (atIndex _ i.val)
    rw [translate_lift R hw n, atIndex_eq _ i]
    have eq := translate_conv R hw (hv i) (by dsimp only [w]; rw [atIndex_eq v i]; exact .refl)
    rw [eq]
  | arr a b ia ib =>
    change translate R (.arr (filled_kind v hv n a) (filled_kind v hv n b)) = .arr _ _
    rw [translate_arr R (filled_kind v hv n a) (filled_kind v hv n b), ia, ib]
  | all b ih =>
    change translate R (.all (filled_kind v hv (n+1) b)) = .all .star _
    rw [translate_star R (filled_kind v hv (n+1) b)]
    exact congrArg (Ty.all .star) (ih (n+1))

/-- Reading an instantiated finite scheme is exactly the simultaneous
replacement of its columns by the readings of its actual outputs F Gᵢ. -/
theorem translate_instance {slots : List Ty} (R : Reader) (e : Finite.SlotExpr slots)
    (hf : HasKind d f Finite.highKind) (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (hk : HasKind d (instantiate (e.omega slots 0) f) .star) :
    translate R hk = fill (atIndex (fun i => translate R (row hf hg i))) 0 e := by
  let v (i : Fin slots.length) := Ty.app f (slots.get i)
  have c : Conv (instantiate (e.omega slots 0) f) (fill (atIndex v) 0 e) := by
    apply FiniteInstances.source_convert e hg (values := atIndex v) (d := 0)
    intro i
    rw [atIndex_eq v i]
    exact .refl
  exact (translate_conv R hk (filled_kind v (row hf hg) 0 e) c).trans
    (translate_fill R v (row hf hg) 0 e)

/-- One target instantiation per distinct source input. No comparison or
representability test is required on the resulting types. -/
theorem eliminate (R : Reader) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q)
    (found : atBinder R hb = some z) (term : F1.HasType (d.map cut) g m z.target) :
    F1.HasType (d.map cut) g m (translate R (kind_inst hb ha)) := by
  have eq := R.exact_source found
  change Ty.all q (key hb).val = .all Finite.highKind (z.body.omega z.inputs 0) at eq
  obtain ⟨rfl, same⟩ := Ty.all.inj eq
  have cb : Conv b (z.body.omega z.inputs 0) := same ▸ (key hb).property.2
  have hi := kind_inst (LocalTrace.unAll (z.source_kind (d := d))) ha
  rw [translate_conv R (kind_inst hb ha) hi (inst_congr cb .refl)]
  let hg := fun i => F1.Embedding.hasKind_embed (z.kind i)
  let vals := List.ofFn (fun i => translate R (row ha hg i))
  have types : ∀ t ∈ vals, F1.HasKind (d.map cut) t .star := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact translate_kind R (row ha hg i)
  have applied := closeSlots_inst term vals (by simp [vals]) types
  rw [translate_instance R z.body ha hg hi]
  exact (first_subst_fill_at z.body (prefixSub vals) 0) ▸ applied

end FrontierResearch.Lowering.TransportColumns
