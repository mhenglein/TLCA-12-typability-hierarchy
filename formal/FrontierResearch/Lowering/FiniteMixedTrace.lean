import FrontierResearch.Lowering.FiniteMixedMarks
import FrontierResearch.Lowering.FiniteMixedInterpretation
import FrontierResearch.Lowering.ReplacementConsumer

/-! A single ordinary declaration for any finite number of distinct
closed monomorphic fixed queries and all live queries of the form λZ.X. -/
namespace FrontierResearch.Lowering.FiniteMixedTrace
open Problem5 Problem5.Omega ConversionCore MonomorphicObservation
open FiniteMixedMarks FiniteMixedInterpretation

/-- Normalize the original inputs and keep one arrow tree per conversion class. -/
def prepare (g : Fin n → Ty) (hk : ∀ i, HasKind [] (g i) Rigid.unary)
    (mono : ∀ i, ForallFree (g i)) : Family where
  trees := (List.ofFn (fun i => ObserverFamily.inputTree (hk i))).eraseDups
  tree := by
    intro t h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_eraseDups.mp h)
    exact (ObserverFamily.input_spec (hk i) (mono i)).1
  nodup := PointwiseCalls.distinct_keys _

/-- Every original spelling is represented, including duplicates and redexes. -/
theorem prepared_fixed (g : Fin n → Ty) (hk : ∀ i, HasKind [] (g i) Rigid.unary)
    (mono : ∀ i, ForallFree (g i)) (i : Fin n) :
    ∃ j : Nat, ∃ t, (prepare g hk mono).trees[j]? = some t ∧ Conv (g i) (.abs .star t) := by
  let t := ObserverFamily.inputTree (hk i)
  have h : t ∈ (prepare g hk mono).trees := List.mem_eraseDups.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp h
  exact ⟨j.val,t,List.getElem?_eq_some_iff.mpr ⟨j.isLt,eq⟩,(ObserverFamily.input_spec (hk i) (mono i)).2⟩

/-- Two supplied inputs prepare the same row exactly when they beta-convert. -/
theorem same_row_iff (ka : HasKind [] a Rigid.unary) (kb : HasKind [] b Rigid.unary)
    (ma : ForallFree a) (mb : ForallFree b) :
    ObserverFamily.inputTree ka = ObserverFamily.inputTree kb ↔ Conv a b := by
  constructor
  · intro eq
    have ca := (ObserverFamily.input_spec ka ma).2
    rw [eq] at ca
    exact ca.trans (ObserverFamily.input_spec kb mb).2.sym
  · intro eq
    unfold ObserverFamily.inputTree
    rw [(ConversionKeys.key_eq_iff ka kb).mpr eq]

/-- The fixed variable represents the original raw call, before normalization. -/
theorem prepared_call (g : Fin n → Ty) (hk : ∀ i, HasKind [] (g i) Rigid.unary)
    (mono : ∀ i, ForallFree (g i)) (i : Fin n) :
    ∃ j : Nat, Conv (interpret (prepare g hk mono).trees (j+1)) (.app (.var 0) (g i)) := by
  obtain ⟨j,t,look,eq⟩ := prepared_fixed g hk mono i
  refine ⟨j,?_⟩
  simp only [interpret,look]
  exact .app .refl eq.sym

/-- The fresh experiment reads H(Gᵢ) as S(Gᵢ V) and H(λZ.X) as S X. -/
def specification (v : Family) (tail : List Kind) : MixedProbe.Data tail where
  rest := rest v.trees tail
  interpret := interpret v.trees
  valid := valid v.trees v.tree tail
  mark := mark v
  unmark := unmark v
  lift_mark := lift_mark v
  unmark_mark := fun b d => unmark_mark v d b
  normal_mark := normal_mark v
  measured i := by
    cases i with
    | zero =>
      change Conv (((interpret v.trees) 0).subst MixedProbe.probe) (ProperEta.etaExpansion.subst (mark v 0))
      have head : mark v 0 0 = .var 0 := mark_head v 0
      change Conv _ (.abs .star (.app ((mark v 0 0).rename Nat.succ) (.var 0)))
      rw [head]
      exact ConversionKeys.passes_conv 3 _
    | succ j =>
      change Conv ((interpret v.trees (j+1)).subst MixedProbe.probe) (mark v 0 (j+1))
      cases h : v.trees[j]? with
      | some t =>
        rw [show mark v 0 (j+1) = _ from (by simpa using mark_fixed v 0 j h)]
        exact measure_fixed h (v.tree _ (List.mem_of_getElem? h))
      | none =>
        rw [show mark v 0 (j+1) = _ from (by simpa using mark_tail v 0 j h)]
        simp only [interpret,h,Ty.subst,MixedProbe.probe]
        exact .refl
  eta_head := ConversionKeys.passes_conv 1 _

/-- One declaration is chosen from the producer alone. Any client passing
the position check may then use higher-order instantiations at that shared
variable, including at results with no convertible first-order type. -/
theorem supplier_and_clients (v : Family) (ctx : F1.FirstContext tail)
    (producer : OmegaTrace.Trace (Rigid.high :: tail) [] u a)
    (ok : MixedProbe.check (specification v tail) [] producer = true) :
    ∃ p, F1.HasType [] [] u p ∧
      HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d g body t}, (c : OmegaTrace.Trace d (OpenObservations.quantify (Rigid.high :: tail) a :: g) body t) →
        ReplacementConsumer.check ReplacementConsumer.headOnly c = true →
        ExactLookup.Ordinary d g (.app (.lam body) u) t := by
  obtain ⟨p,supply,back,_⟩ := MixedProbe.uniform (specification v tail) (first_context v.trees ctx) producer ok
  exact ⟨p,supply,back,fun c hc => ReplacementConsumer.whole supply back c hc⟩

end FrontierResearch.Lowering.FiniteMixedTrace
