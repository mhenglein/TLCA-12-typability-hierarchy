import FrontierResearch.Lowering.PackedObservationFamily
import FrontierResearch.Lowering.IndependentProbeProgram

/-! A single source from #4 realizes observations of unbounded width.
One declaration still works for every resulting caller. -/
namespace FrontierResearch.Lowering.PackedCallers
open Problem5 Problem5.Omega PackedObservationFamily
open IndependentProbeExamples (scheme original)
open UnaryProbe (idInput arrowInput)

private abbrev square (t : Ty) := Ty.arr t t
private abbrev interface (a b : Ty) :=
  IndependentProbes.source a b (square a) (square b) a b (square a) (square b)

def request (ts : Targets) := interface (ts.pack id) (ts.pack square)

private theorem pack_property (ts : Targets) (p : Ty → Prop)
    (arr : ∀ {a b}, p a → p b → p (.arr a b)) (f : Ty → Ty)
    (ok : ∀ t ∈ ts.types, p (f t)) : p (ts.pack f) := by
  induction ts with
  | last k b => exact ok _ (.head _)
  | cons k b rest ih => exact arr (ok _ (.head _)) (ih (fun t mem => ok _ (.tail _ mem)))

private theorem pack_eval (ts : Targets) (f : Ty) (v : Ty → Ty) (ev : ∀ t, Conv (.app f t) (v t)) :
    Conv (.app (observer ts) f) (ts.pack v) := by
  apply (observer_at ts f).trans
  induction ts with
  | last k b => exact ev _
  | cons k b rest ih => exact .arr (ev _) ih

private theorem kinds (ts : Targets) (ok : ∀ t ∈ ts.types, F1.HasKind [] t .star) :
    F1.HasKind [] (request ts) .star := by
  let P := fun t => F1.HasKind [] t .star
  have a := pack_property ts P F1.HasKind.arr id ok
  have b := pack_property ts P F1.HasKind.arr square (fun t mem => .arr (ok t mem) (ok t mem))
  exact IndependentProbes.source_first_kind a b (.arr a a) (.arr b b) a b (.arr a a) (.arr b b)

/-- Use the packed observer as the actual higher-order instance in the
original declaration of E. Its two closed monomorphic inputs are unchanged. -/
theorem caller (ts : Targets) (ok : ∀ t ∈ ts.types, F1.HasKind [] t .star) :
    HasType [] [scheme] (.var 0) (request ts) := by
  have kh := observer_kind (fun t mem => F1.Embedding.hasKind_embed (ok t mem))
  have inst := HasType.inst (HasType.var (i := 0) (g := [scheme]) rfl (LocalKinding.proper original)) kh
  have l := pack_eval ts idInput id (fun _ => .beta)
  have r := pack_eval ts arrowInput square (fun _ => .beta)
  exact .conv inst (IndependentProbes.source_congr l r (.arr l l) (.arr r r) l r (.arr l l) (.arr r r))
    (F1.Embedding.hasKind_embed (kinds ts ok))

/-- Quantify the replacement declaration before the size, target points,
or decoder is supplied. The raw subject E and the demanded type are fixed. -/
theorem all_callers : ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
    ∀ ts : Targets, (∀ t ∈ ts.types, F1.HasKind [] t .star) →
      HasType [] [scheme] (.var 0) (request ts) ∧ F1.HasType [] [p] (.var 0) (request ts) := by
  obtain ⟨choice,val,use⟩ := IndependentProbeLowering.three_fixed (outer := [Rigid.high]) original
  exact ⟨_,val,fun ts ok => ⟨caller ts ok,use trivial (kinds ts ok) (caller ts ok)⟩⟩

/-- Every positive observation width occurs at this one original high
declaration and at one F₁ replacement of the same term. -/
theorem unbounded : ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧ ∀ m : Nat,
    ∃ ts : Targets, HasType [] [scheme] (.var 0) (request ts) ∧
      F1.HasType [] [p] (.var 0) (request ts) ∧
      (∀ {n} (ps : Fin n → Ty) {d}, HasKind [] d (GenericInterfaceSelectors.arrows n .star) →
        Reads d ps ts idInput → Reads d ps ts arrowInput → m+1 ≤ n) := by
  obtain ⟨p,val,all⟩ := all_callers
  refine ⟨p,val,?_⟩
  intro m
  obtain ⟨ts,len,sep,inh,_⟩ := inhabited_targets m
  obtain ⟨before,after⟩ := all ts (fun t mem => F1.Boundary.typing_is_proper (inh t mem))
  refine ⟨ts,before,after,?_⟩
  intro n ps d kd l r
  simpa only [← len] using (minimum_points ts sep).1 ps kd l r

end FrontierResearch.Lowering.PackedCallers
