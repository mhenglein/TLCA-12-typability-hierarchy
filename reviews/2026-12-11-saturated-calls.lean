import FrontierResearch.Lowering.SaturatedCalls

namespace FrontierResearch.Lowering.SaturatedCallsClient

open Problem5 Problem5.Omega Subject SubjectPreservation
open SaturatedCalls

abbrev U : Ty := Rigid.unitTy
abbrev W : Ty := ObserverVariable.W

private theorem uk (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem id_first (d : List Kind) (g : List Ty) :
    F1.HasType d g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem k_first (d : List Kind) (g : List Ty) :
    F1.HasType d g Term.kestrel W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))

def nestedI : Term :=
  .app (.var 0) (.app (.var 0) (.var 1))

theorem nestedI_covered : Covered .identity 0 nestedI := by
  exact .idCall (.idCall (.other (by decide)))

theorem nestedI_contractum_typed :
    F1.HasType [] [U] (Subject.inst nestedI Term.identity) U := by
  have y : F1.HasType [] [U] (.var 0) U := .var rfl (uk [])
  have iy : F1.HasType [] [U] (.app Term.identity (.var 0)) U :=
    .app (.inst (id_first [] [U]) (uk [])) y
  have iiy : F1.HasType [] [U]
      (.app Term.identity (.app Term.identity (.var 0))) U :=
    .app (.inst (id_first [] [U]) (uk [])) iy
  simpa [nestedI, Subject.inst, Subject.subst, Subject.one] using iiy

theorem nestedI_exact :
    F1.HasType [] [U] (.app (.lam nestedI) Term.identity) U ↔
      F1.HasType [] [U] (Subject.inst nestedI Term.identity) U := by
  exact exact_iff (d := []) (g := [U]) (t := U) (vs := [])
    nestedI_covered (by
      intro t ht
      simpa [List.mem_singleton.mp ht] using uk [])

theorem nestedI_original_typed :
    F1.HasType [] [U] (.app (.lam nestedI) Term.identity) U :=
  nestedI_exact.mpr nestedI_contractum_typed

def nestedK : Term :=
  .lam (.app (.app (.var 1) (.var 0)) (.var 0))

theorem nestedK_covered : Covered .kestrel 0 nestedK := by
  exact .lam (.kCall (.other (by decide)) (.other (by decide)))

theorem nestedK_contractum_typed :
    F1.HasType [] [] (Subject.inst nestedK Term.kestrel) (.arr U U) := by
  have y : F1.HasType [] [U] (.var 0) U := .var rfl (uk [])
  have kyy : F1.HasType [] [U]
      (.app (.app Term.kestrel (.var 0)) (.var 0)) U := by
    have kk := F1.HasType.inst (k_first [] [U]) (uk [])
    have kku := F1.HasType.inst kk (uk [])
    exact .app (.app kku y) y
  have result : F1.HasType [] []
      (.lam (.app (.app Term.kestrel (.var 0)) (.var 0))) (.arr U U) :=
    .lam (uk []) kyy
  have krename : Subject.rename Nat.succ Term.kestrel = Term.kestrel := by
    rfl
  simpa [nestedK, Subject.inst, Subject.subst, Subject.one, Subject.lift,
    krename] using result

theorem nestedK_exact :
    F1.HasType [] [] (.app (.lam nestedK) Term.kestrel) (.arr U U) ↔
      F1.HasType [] [] (Subject.inst nestedK Term.kestrel) (.arr U U) := by
  exact exact_iff (d := []) (g := []) (t := .arr U U) (vs := [])
    nestedK_covered (by simp [SubjectPreservation.WellFormed])

theorem nestedK_original_typed :
    F1.HasType [] [] (.app (.lam nestedK) Term.kestrel) (.arr U U) :=
  nestedK_exact.mpr nestedK_contractum_typed

theorem rejects_bare_identity :
    ¬ Covered .identity 0 (.var 0) := by
  intro h
  cases h with
  | other ne => exact ne rfl

theorem rejects_partial_k :
    ¬ Covered .kestrel 0 (.app (.var 0) (.var 1)) := by
  intro h
  cases h with
  | app fn _ =>
      cases fn with
      | other ne => exact ne rfl

-- The discarded argument still has to type-check in the original context.
theorem both_inputs (call : F1.HasType d g (.app (.app Term.kestrel a) b) t) (wf : WellFormed d g) :
    F1.HasType d g a t ∧ ∃ y, F1.HasType d g b y := by
  obtain ⟨y, _, _, discard⟩ := SpliceFirst.app_parts call rfl
  exact ⟨typing_steps call wf (SpliceOmega.selected_reduces_head _ _), y, discard⟩

end FrontierResearch.Lowering.SaturatedCallsClient
