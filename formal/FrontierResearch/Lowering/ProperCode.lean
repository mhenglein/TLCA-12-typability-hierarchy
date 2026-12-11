import FrontierResearch.Lowering.CanonicalOperation
import FrontierResearch.Lowering.RecursiveCuts
import FrontierResearch.Lowering.ProperInputs

/-! The canonical code for a proper type recovers its Fω meaning. Substitution
is literal binding of codes. These facts apply in any ambient kind context. -/
namespace FrontierResearch.Lowering.ProperCode
open Problem5 Problem5.Omega ArrowObservationAlgebra GenericInterfaceSelectors
open CanonicalCuts OperationExpressions BinaryPresentation RecursiveCuts

def meaning (key : Key) : Ty := CanonicalOperation.meaning key.1

def TypedNames (ctx : List Kind) (c : Code n k) : Prop :=
  ∀ key ∈ c.names, HasKind ctx (meaning key) (operationKind key.2)

/-- Even the full list of names has arities justified by the original type. -/
theorem ground {t : Ty} (ht : HasKind ctx t .star) :
    TypedNames ctx (compile ctx 0 t ht) ∧
      Conv ((compile ctx 0 t ht).eval meaning Fin.elim0) t := by
  let p := extract [] ctx t
  let child (u : {x // x ∈ p.children}) :=
    compile ctx 0 u.val (children_kind (locals := []) (ctx := ctx) (t := t) ht u.val u.property)
  have eq : compile ctx 0 t ht = node p.operation (p.children.attach.map child) := by
    exact compile_ground_node ctx t ht
  have sub (u : {x // x ∈ p.children}) : TypedNames ctx (child u) ∧
      Conv ((child u).eval meaning Fin.elim0) u.val :=
    ground (children_kind (locals := []) (ctx := ctx) (t := t) ht u.val u.property)
  rw [eq]
  constructor
  · apply node_good (P := fun key => HasKind ctx (meaning key) (operationKind key.2))
    · simpa [meaning,List.length_attach,p.complete,p] using CanonicalOperation.extracted_kind ht
    · intro c hc
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
      exact (sub u).1
  · rw [node_eval,List.map_map]
    have children := ProperInputs.apply_map_congr p.children.attach
      (fun u => (child u).eval meaning Fin.elim0) Subtype.val
      (CanonicalOperation.meaning p.operation) (fun u _ => (sub u).2)
    apply Conv.trans _ (CanonicalOperation.extracted_apply ht)
    simpa [meaning,Function.comp_def] using children
termination_by treeSize t
decreasing_by exact children_smaller (locals := []) (ctx := ctx) (t := t) ht u.val u.property

def value {n : Nat} (t : Value (formalContext n ctx)) : Code n 0 :=
  compile ctx n t.raw t.kind

theorem value_fill (t : Value (formalContext n ctx)) (a : Fin n → Value ctx) :
    (value t).bind (fun i => value (n := 0) (a i)) =
      value (n := 0) (ProperInputs.fill t a) := by
  exact (RecursiveCuts.compile_subst ctx n t.raw t.kind (fun i => (a i).raw)
    (fun i => (a i).kind) (ProperInputs.fill t a).kind).symm

theorem value_names (t : Value (formalContext n ctx)) : TypedNames ctx (value t) := by
  let unit : Value ctx := ofKind (show HasKind ctx Rigid.unitTy .star from .all (.arr (.var rfl) (.var rfl)))
  let a (_ : Fin n) := unit
  intro key hk
  have kept := (value t).names_subset_bind (fun i => value (n := 0) (a i)) hk
  rw [value_fill] at kept
  exact (ground (ProperInputs.fill t a).kind).1 key kept

def encode (kt : HasKind ctx t .star) : Code 0 0 := value (n := 0) (ofKind kt)

def operator (kf : HasKind ctx f (arrows n .star)) : Code n 0 :=
  value (ofKind (ProperInputs.probe_kind kf))

theorem encode_names (kt : HasKind ctx t .star) : TypedNames ctx (encode kt) :=
  (ground (ofKind kt).kind).1

theorem operator_names (kf : HasKind ctx f (arrows n .star)) : TypedNames ctx (operator kf) :=
  value_names (ofKind (ProperInputs.probe_kind kf))

theorem restore (kt : HasKind ctx t .star) : Conv ((encode kt).eval meaning Fin.elim0) t :=
  (ground (ofKind kt).kind).2.trans (toNormal kt).sym

theorem encode_iff (ht : HasKind ctx t .star) (hu : HasKind ctx u .star) :
    encode ht = encode hu ↔ Conv t u := by
  constructor
  · intro eq
    have left := restore ht
    rw [eq] at left
    exact left.sym.trans (restore hu)
  · intro cv
    have eq := ObserverPairs.same_normal (ofKind ht).normal (ofKind hu).normal
      ((toNormal ht).sym.trans (cv.trans (toNormal hu)))
    exact congrArg (fun v : Value ctx => value (n := 0) v) (ProperInputs.value_ext eq)

/-- The code of one function works at every vector of well-kinded proper arguments. -/
theorem call (kf : HasKind ctx f (arrows n .star)) {a : Fin n → Ty}
    (ka : ∀ i, HasKind ctx (a i) .star) :
    (operator kf).bind (fun i => encode (ka i)) = encode (StateTransition.vector_kind kf ka) :=
  (value_fill (ofKind (ProperInputs.probe_kind kf)) (fun i => ofKind (ka i))).trans
    (congrArg (fun x : Value ctx => value (n := 0) x) (ProperInputs.fill_eq_normal kf ka))

end FrontierResearch.Lowering.ProperCode
