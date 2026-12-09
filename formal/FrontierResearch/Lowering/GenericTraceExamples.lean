import FrontierResearch.Lowering.GenericTrace
import FrontierResearch.Lowering.TransportRead

/-! A shared generic function and argument at two different type arguments.
The positive example constructs both values, iterates the function, and
checks the entire source tree. -/
namespace FrontierResearch.Lowering.GenericTraceExamples

open Problem5 Problem5.Omega OmegaTrace GenericInterface GenericTrace LocalKinding
open ConversionNormal ConversionKeys FiniteClients

private abbrev U := Rigid.unitTy
private abbrev B := Inhabitation.independentType
private theorem uk : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem bk : HasKind d B .star := .all (.all (.arr (.var rfl) (.var rfl)))

/-- A fixed small number of parallel developments supplies a convenient
equality proof in examples. The checker itself uses the total normalizer. -/
private theorem ofKind_two (h : HasKind d t k) (norm : isNormal (passes 2 t) = true) :
    ofKind h = parse d (passes 2 t) :=
  congrArg (parse d) (key_of_normal h ((isNormal_iff _).mp norm) (passes_conv 2 t))

private theorem inspect_two (d : List Kind) (t : Ty)
    (hk : ProducersReadback.infer d t = some .star) (hn : isNormal (passes 2 t) = true) :
    inspect d t = parse d (passes 2 t) :=
  (inspect_of_kind (ProducersReadback.infer_iff.mp hk)).trans (ofKind_two _ hn)

private theorem recover_two (h : HasKind d t .star) (hn : isNormal (passes 2 t) = true) :
    TransportFamilyRead.recover h = TransportFamilyRead.read d (passes 2 t) :=
  congrArg (TransportFamilyRead.read d) (key_of_normal h ((isNormal_iff _).mp hn) (passes_conv 2 t))

def output (t : Trace d g m a) := (check t).map Form.target

theorem output_lower (t : Trace d g m a) (ok : output t = some b) :
    F1.HasType (d.map LocalProjection.cut) (targets (g.map (inspect d))) m b := by
  obtain ⟨out,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact lower t h

private abbrev inputX := Ty.abs .star (.var 2)
private abbrev inputU := Ty.abs .star U
private abbrev obsX := Ty.app (.var 0) inputX
private abbrev obsU := Ty.app (.var 0) inputU
private abbrev leaves := Ty.arr obsX (.arr obsU obsX)
def scheme := Ty.all Finite.highKind leaves
def value := Ty.all .star scheme
def carrier := Ty.all .star (.arr scheme scheme)

private theorem xk : HasKind [Finite.highKind,.star] obsX .star := .app (.var rfl) (.abs (.var rfl))
private theorem fk : HasKind [Finite.highKind,.star] obsU .star := .app (.var rfl) (.abs uk)
private theorem sk : HasKind [.star] scheme .star := .all (.arr xk (.arr fk xk))
private theorem vk : HasKind [] value .star := .all sk
private theorem ck : HasKind [] carrier .star := .all (.arr sk sk)

private abbrev firstX := U
private abbrev secondX := Ty.arr U U
private abbrev firstH := Ty.abs Finite.unaryKind U
private abbrev secondH := Ty.abs Finite.unaryKind (.app (.var 0) U)
private theorem firstHK : HasKind [] firstH Finite.highKind := .abs uk
private theorem secondHK : HasKind [] secondH Finite.highKind := .abs (.app (.var rfl) uk)

def outAt (x h : Ty) := instantiate (leaves.subst (liftSub (oneSub x))) h
def continuation := Ty.arr (outAt firstX firstH) (.arr (outAt secondX secondH) U)

private theorem outKind (hx : HasKind [] x .star) (hh : HasKind [] h Finite.highKind) :
    HasKind [] (outAt x h) .star := kind_inst (LocalTrace.unAll (kind_inst sk hx)) hh
private theorem contKind : HasKind [] continuation .star := .arr (outKind uk firstHK) (.arr (outKind (.arr uk uk) secondHK) uk)

def spine : Nat → Term
  | 0 => .var 2
  | n+1 => .app (.var 1) (spine n)

private abbrev ctx := [continuation,carrier,value]

def spineTrace (hx : HasKind [] x .star) : (n : Nat) → Trace [] ctx (spine n) (instantiate scheme x)
  | 0 => .inst (.var rfl vk) hx
  | n+1 => .app (.inst (.var (i := 1) rfl ck) hx) (spineTrace hx n)

def useTrace (hx : HasKind [] x .star) (hh : HasKind [] h Finite.highKind) (n : Nat) :
    Trace [] ctx (spine n) (outAt x h) := .inst (spineTrace hx n) hh

def client (n m : Nat) := Term.lam (.lam (.lam (.app (.app (.var 0) (spine n)) (spine m))))
def clientTrace (n m : Nat) : Trace [] [] (client n m) (.arr value (.arr carrier (.arr continuation U))) :=
  .lam vk (.lam ck (.lam contKind (.app (.app (.var rfl contKind) (useTrace uk firstHK n))
    (useTrace (.arr uk uk) secondHK m))))

/-- Both inputs are supplied by closed raw terms. -/
def producer : Trace [] [] Term.kestrel value :=
  .gen (.gen (.lam xk (.lam fk (.var rfl xk))))
def identityCarrier : Trace [] [] Term.identity carrier := .gen (.lam sk (.var rfl sk))
def closedTerm (n m : Nat) := Term.app (.app (client n m) Term.kestrel) Term.identity
def closedTrace (n m : Nat) : Trace [] [] (closedTerm n m) (.arr continuation U) :=
  .app (.app (clientTrace n m) producer) identityCarrier

private def env : List Form := [parse [] (passes 2 continuation), parse [] carrier, parse [] value]
private def atX (x : Ty) := (parse [.star] scheme).sub (oneSub x) (oneSub U)

private theorem spine_run (hx : HasKind [] x .star) (n : Nat) :
    run (spineTrace hx n) env = some (atX x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run (.inst (.var (g := ctx) (i := 1) rfl ck) hx) env).bind (fun fn => (run (spineTrace hx n) env).bind (applyForms fn)) = _
    rw [ih]
    rfl

private abbrev r0 := Ty.arr U (.arr U U)
private abbrev r1 := Ty.arr secondX (.arr U secondX)
def resultContinuation := Ty.arr r0 (.arr r1 U)

private theorem firstUse (n : Nat) : run (useTrace uk firstHK n) env = some (parse [] r0) := by
  change (run (spineTrace uk n) env).bind (specialize firstHK) = _
  rw [spine_run]
  change some (Form.arr (inspect [] (.app firstH inputU))
    (.arr (inspect [] (.app firstH inputU)) (inspect [] (.app firstH inputU)))) = _
  rw [inspect_two _ _ rfl rfl]
  rfl

private theorem secondUse (n : Nat) :
    run (useTrace (.arr uk uk) secondHK n) env = some (parse [] r1) := by
  change (run (spineTrace (.arr uk uk) n) env).bind (specialize secondHK) = _
  rw [spine_run]
  change some (Form.arr (inspect [] (.app secondH (.abs .star secondX)))
    (.arr (inspect [] (.app secondH inputU)) (inspect [] (.app secondH (.abs .star secondX))))) = _
  rw [inspect_two [] (.app secondH (.abs .star secondX)) rfl rfl,
      inspect_two [] (.app secondH inputU) rfl rfl]
  rfl

private theorem env_eq : [ofKind contKind, ofKind ck, ofKind vk] = env := by
  rw [ofKind_two contKind rfl, ofKind_two ck rfl, ofKind_two vk rfl]
  rfl

private theorem client_run (n m : Nat) : check (clientTrace n m) =
    some (.arr (parse [] value) (.arr (parse [] carrier) (.arr (parse [] resultContinuation) (parse [] U)))) := by
  let t := Trace.app (Trace.app (.var (g := ctx) (i := 0) rfl contKind) (useTrace uk firstHK n))
    (useTrace (.arr uk uk) secondHK m)
  have body : run t env = some (parse [] U) := by
    simp only [t, run, firstUse, secondUse]
    rfl
  change (((run t [ofKind contKind, ofKind ck, ofKind vk]).map (Form.arr (ofKind contKind))).map
    (Form.arr (ofKind ck))).map (Form.arr (ofKind vk)) = _
  rw [env_eq, body]
  rw [ofKind_two contKind rfl, ofKind_two ck rfl, ofKind_two vk rfl]
  rfl

private theorem producer_run : check producer = some (parse [] value) := by
  simp only [check, producer, run, generalize]
  erw [recover_two vk rfl, recover_two sk rfl]
  rfl

private theorem carrier_run : check identityCarrier = some (parse [] carrier) := by
  simp only [check, identityCarrier, run, generalize]
  erw [recover_two ck rfl, ofKind_two sk rfl]
  rfl

private theorem closed_run (n m : Nat) : check (closedTrace n m) =
    some (Form.arr (parse [] resultContinuation) (parse [] U)) := by
  change ((check (clientTrace n m)).bind (fun fn => (check producer).bind (applyForms fn))).bind
    (fun fn => (check identityCarrier).bind (applyForms fn)) = _
  rw [client_run, producer_run, carrier_run]
  rfl

/-- The same f passes the same p through each branch. The first call makes
two inputs equal. The second keeps them distinct. Both values are constructed
inside the closed term, and the two iteration counts are independent. -/
theorem closed_at_every_depth (n m : Nat) :
    output (closedTrace n m) = some (.arr resultContinuation U) ∧
    HasType [] [] (closedTerm n m) (.arr continuation U) ∧
    F1.HasType [] [] (closedTerm n m) (.arr resultContinuation U) := by
  have ok : output (closedTrace n m) = some (.arr resultContinuation U) := by
    rw [output, closed_run]
    rfl
  exact ⟨ok, (closedTrace n m).typing, output_lower _ ok⟩

private theorem r0k : HasKind [] r0 .star := .arr uk (.arr uk uk)
private theorem r1k : HasKind [] r1 .star := .arr (.arr uk uk) (.arr uk (.arr uk uk))
private theorem rk : HasKind [] resultContinuation .star := .arr r0k (.arr r1k uk)
private abbrev consumer := Term.lam (.lam Term.identity)
private def consumerTrace : Trace [] [] consumer resultContinuation :=
  .lam r0k (.lam r1k (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))

def finished (n m : Nat) := Term.app (closedTerm n m) consumer
def finishedTrace (n m : Nat) : Trace [] [] (finished n m) U :=
  .app (.conv (closedTrace n m) (passes_conv 2 (.arr continuation U)) (.arr rk uk)) consumerTrace

/-- The original six-rule tree includes a proper conversion of the continuation
type. Every value, including the continuation, is supplied. -/
theorem finished_at_every_depth (n m : Nat) :
    output (finishedTrace n m) = some U ∧ HasType [] [] (finished n m) U ∧ F1.HasType [] [] (finished n m) U := by
  have cons : check consumerTrace = some (parse [] resultContinuation) := by
    simp only [check, consumerTrace, run, generalize]
    erw [recover_two (d := []) (t := U) uk rfl, ofKind_two r0k rfl, ofKind_two r1k rfl,
      ofKind_two (d := [.star]) (t := .var 0) (k := .star) (.var rfl) rfl]
    rfl
  have ok : output (finishedTrace n m) = some U := by
    change (((check (closedTrace n m)).bind (fun fn => (check consumerTrace).bind (applyForms fn))).map Form.target) = _
    rw [closed_run, cons]
    rfl
  exact ⟨ok, (finishedTrace n m).typing, output_lower _ ok⟩

/-- The closed-input reader's previously impossible arrow has a stronger
domain here. Both target columns are visible before the ordinary call. -/
theorem old_identity_repaired :
    output TransportBoundary.trace = some (.arr (.all .star B) B) ∧
    F1.HasType [] [] Term.identity (.arr (.all .star B) B) := by
  have h : output TransportBoundary.trace = some (.arr (.all .star B) B) := by
    simp only [output, check, TransportBoundary.trace, run]
    erw [ofKind_two (.all TransportBoundary.open_kind) rfl]
    rfl
  exact ⟨h, output_lower _ h⟩

end FrontierResearch.Lowering.GenericTraceExamples
