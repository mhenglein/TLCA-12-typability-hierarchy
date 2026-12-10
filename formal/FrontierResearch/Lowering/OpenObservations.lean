import FrontierResearch.Lowering.SharedLookup
import FrontierResearch.Lowering.PointwiseCarrier

/-! Relative to the variables of a universal prefix, an observed type can be
supplied by a proper slot. The prefix may contain kinds of any order. -/
namespace FrontierResearch.Lowering.OpenObservations

open Problem5 Problem5.Omega SchemeObservation LocalColumns

/-- Close a type in de Bruijn context order. The head of the list becomes
the innermost universal. -/
def quantify : List Kind → Ty → Ty
  | [], a => a
  | k :: ks, a => quantify ks (.all k a)

theorem quantify_conv (ks : List Kind) (cv : Conv a b) : Conv (quantify ks a) (quantify ks b) := by
  induction ks generalizing a b with
  | nil => exact cv
  | cons _ _ ih => exact ih (.all cv)

theorem quantify_kind (ka : HasKind ks a .star) : HasKind [] (quantify ks a) .star := by
  induction ks generalizing a with
  | nil => exact ka
  | cons k ks ih => exact ih (.all ka)

/-- Open every binder at a fresh variable of its own kind. This keeps
both the raw subject and the exact open result. -/
theorem open_prefix (source : HasType [] [] m (quantify ks a)) : HasType ks [] m a := by
  induction ks generalizing a with
  | nil => exact source
  | cons k ks ih =>
    have outer := ih (a := .all k a) source
    have weak := PointwiseSource.under_binder outer k
    have inst := HasType.inst weak (HasKind.var (i := 0) (d := k :: ks) rfl)
    simpa only [List.map_nil, PointwiseCarrier.instantiate_fresh] using inst

private theorem closed_shift (hp : HasKind [] p .star) : p.rename Nat.succ = p := by
  rw [← ConversionNormal.substVarRename]
  exact Shared.closed_omega_sub hp _

/-- The open proof uses the same closed assumption at every prefix depth. -/
theorem close_over (hp : HasKind [] p .star)
    (h : HasType ks [p] m b) : HasType [] [p] m (quantify ks b) := by
  induction ks generalizing b with
  | nil => exact h
  | cons k ks ih =>
    apply ih (b := .all k b)
    apply HasType.gen (g := [p])
    simpa only [List.map_cons, List.map_nil, closed_shift hp] using h

private theorem weaken_closed (h : HasType [] [p] (.var 0) a) :
    HasType d [p] (.var 0) a := by
  have w := PointwiseSource.substitute_types (e := d) (s := Ty.var) h (fun {_ _} look => by simp at look)
  simpa only [List.map_cons, List.map_nil, ConversionCore.tyIdentity] using w

/-- Recover the original declaration from the independent scheme, even
when the observed types mention the prefix variables or contain universals. -/
theorem specialize {v : Fin n → Ty} (hv : ∀ i, HasKind ks (v i) .star)
    (kp : HasKind [] (independent n e) .star) :
    HasType d [independent n e] (.var 0) (quantify ks (e.subst (atIndex v))) := by
  apply weaken_closed
  apply close_over kp
  apply instantiate_slots (args := List.ofFn v)
  · simpa using HasType.var (d := ks) (g := [independent n e]) (i := 0) rfl
      (ProducersSyntax.omega_closed kp)
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hv i

/-- A single closed lookup at the original type justifies replacing its
assumption in every Fω client, including clients with other free variables. -/
theorem replace_from_closed (kp : HasKind [] p .star)
    (lookup : HasType [] [p] (.var 0) a) (source : HasType d (a :: ctx) m t) :
    HasType d (p :: ctx) m t := by
  apply SingleObservation.replace_closed_assumption _ _ (closed_shift (LocalKinding.proper lookup))
    (closed_shift kp) _ source
  intro d g i look
  apply SpliceOmega.typing_rename (weaken_closed (d := d) lookup) (fun _ => i)
  intro j b hj
  cases j with
  | zero => cases hj; exact look
  | succ j => simp at hj

/-- Replace the observed declaration throughout an arbitrary Fω client.
The subject, output and remaining term assumptions are unchanged. -/
theorem replace_in_omega {v : Fin n → Ty} (hv : ∀ i, HasKind ks (v i) .star)
    (kp : HasKind [] (independent n e) .star)
    (source : HasType d (quantify ks (e.subst (atIndex v)) :: ctx) m t) :
    HasType d (independent n e :: ctx) m t :=
  replace_from_closed kp (specialize hv kp) source

/-- Every variable request at an F₁ type is served in F₁ by the same
independent declaration. No condition on the equality of the observations
is needed in this direction. -/
theorem clients {v : Fin n → Ty} (hv : ∀ i, HasKind ks (v i) .star)
    (kp : F1.HasKind [] (independent n e) .star)
    (ctx : F1.FirstContext d) (kt : F1.HasKind d t .star)
    (request : HasType d [quantify ks (e.subst (atIndex v))] (.var 0) t) :
    F1.HasType d [independent n e] (.var 0) t := by
  apply (ExactLookup.variable_iff (i := 0) ctx rfl (Shared.closed_kind kp) kt).mp
  exact replace_in_omega hv (F1.Embedding.hasKind_embed kp) request

end FrontierResearch.Lowering.OpenObservations
