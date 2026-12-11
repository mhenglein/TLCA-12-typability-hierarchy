import FrontierResearch.Lowering.NeutralSlotLowering

/-! Collect observations directly from the source annotations that the trace
checker reads. The independent replay test then certifies the result. -/
namespace FrontierResearch.Lowering.ObservedInputs
open Problem5 Problem5.Omega OmegaTrace NeutralSlotLowering

abbrev Input := {x : Ty // HasKind [] x Rigid.unary}

/-- Read the immediate argument at the distinguished H, including occurrences
inside ordinary applications. Descend under both kinds of type binder. -/
def collect (depth : Nat) : Ty → List Input
  | .var _ => []
  | .all _ b | .abs _ b => collect (depth + 1) b
  | .arr a b => collect depth a ++ collect depth b
  | .app f a =>
    let children := collect depth f ++ collect depth a
    if f = .var depth then
      if ha : ProducersReadback.infer [] a = some Rigid.unary then
        ⟨a,ProducersReadback.infer_iff.mp ha⟩ :: children
      else children
    else children

private theorem body_kind (h : HasKind d (.all q b) .star) : HasKind (q :: d) b .star := by
  cases h
  assumption

private def atType (depth : Nat) (h : HasKind d a k) : List Input :=
  collect depth (ConversionKeys.key h).val

/-- Variable occurrences inherit their declaration. At conversions the check
works up to β. Read the domains, results and instances inspected by traceOK. -/
def gather (depth : Nat) (v : Trace d g m a) : List Input :=
  match v with
  | .var _ _ => []
  | .lam hk v => atType depth hk ++ gather depth v
  | .app f x =>
    atType depth (LocalKinding.proper (.app f.typing x.typing)) ++ gather depth f ++ gather depth x
  | .gen v => gather (depth+1) v
  | .inst v hk =>
    atType (depth+1) (body_kind (LocalKinding.proper v.typing)) ++ atType depth hk ++ gather depth v
  | .conv v _ _ => gather depth v

def table (v : Trace d g m a) : (n : Nat) × Table n :=
  let entries := gather 0 v
  ⟨_,prepare (fun (i : Fin entries.length) => (entries.get i).val)
    (fun i => (entries.get i).property)⟩

def accepts (v : Trace (Rigid.high :: tail) [] m a) : Bool :=
  SlotRecognition.traceOK (reader (table v).2 tail) [] v

/-- No table, target term typing, or choice of callers is an input. -/
theorem uniform (ctx : F1.FirstContext tail) (v : Trace (Rigid.high :: tail) [] m a)
    (ok : accepts v = true) :
    ∃ p, F1.HasType [] [] m p ∧
      HasType [] [p] (.var 0) (OpenObservations.quantify (Rigid.high :: tail) a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify (Rigid.high :: tail) a] (.var 0) t →
          F1.HasType d [p] (.var 0) t :=
  NeutralSlotLowering.uniform (table v).2 ctx v ok

end FrontierResearch.Lowering.ObservedInputs
