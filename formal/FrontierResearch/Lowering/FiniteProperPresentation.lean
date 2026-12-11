import FrontierResearch.Lowering.ProperCode

/-! One finite first-order signature for all applications of finitely many
Fω functions to finitely many proper types. Each function has its own arity. -/
namespace FrontierResearch.Lowering.FiniteProperPresentation
open Problem5 Problem5.Omega GenericInterfaceSelectors OperationExpressions BinaryPresentation

structure FunctionIn (ctx : List Kind) where
  arity : Nat
  raw : Ty
  kind : HasKind ctx raw (arrows arity .star)

structure Call (fs : Fin f → FunctionIn ctx) (points : Nat) where
  fn : Fin f
  args : Fin (fs fn).arity → Fin points

def Call.output {fs : Fin f → FunctionIn ctx} (c : Call fs p) (v : Fin p → Ty) : Ty :=
  applyVector (fs c.fn).raw (fun i => v (c.args i))

/-- All values and functions use one signature and one Fω interpretation.
Each function receives a single expression, shared by all of its calls. -/
structure Presentation (fs : Fin f → FunctionIn ctx) (v : Fin p → Ty) where
  arities : List Nat
  interpretation : Fin arities.length → Ty
  kind : ∀ i, HasKind ctx (interpretation i) (operationKind (arities.get i))
  form : ∀ i, Expr arities (fs i).arity 0
  point : Fin p → Expr arities 0 0
  recoverPoint : ∀ i, Conv ((point i).eval interpretation Fin.elim0) (v i)
  recoverCall : ∀ c : Call fs p,
    Conv (((form c.fn).bind (fun j => point (c.args j))).eval interpretation Fin.elim0) (c.output v)
  equalCalls : ∀ c d : Call fs p, Conv (c.output v) (d.output v) ↔
    (form c.fn).bind (fun j => point (c.args j)) = (form d.fn).bind (fun j => point (d.args j))
  equalPoint : ∀ (c : Call fs p) i, Conv (c.output v) (v i) ↔
    (form c.fn).bind (fun j => point (c.args j)) = point i

private theorem lower_eq {a b : Code n k} {ha : a.names ⊆ keys} {hb : b.names ⊆ keys} (e : a = b) :
    a.lower keys ha = b.lower keys hb := by cases e; rfl

/-- The finite presentation exists for arbitrary proper inputs, including
zero inputs and functions of different arities in the same system. -/
def build (fs : Fin f → FunctionIn ctx) (v : Fin p → Ty) (kv : ∀ i, HasKind ctx (v i) .star) :
    Presentation fs v := by
  let g (i : Fin f) := ProperCode.operator (fs i).kind
  let a (i : Fin p) := ProperCode.encode (kv i)
  let keys := (List.ofFn (fun i => (g i).names)).flatten ++ (List.ofFn (fun i => (a i).names)).flatten
  have fg (i : Fin f) : (g i).names ⊆ keys := fun _ h =>
    List.mem_append_left _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)
  have fa (i : Fin p) : (a i).names ⊆ keys := fun _ h =>
    List.mem_append_right _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)
  have good (key : Key) (hk : key ∈ keys) : HasKind ctx (ProperCode.meaning key) (operationKind key.2) := by
    rcases List.mem_append.mp hk with fns | points
    · obtain ⟨_,inFs,mem⟩ := List.mem_flatten.mp fns
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inFs
      exact ProperCode.operator_names (fs i).kind key mem
    · obtain ⟨_,inPs,mem⟩ := List.mem_flatten.mp points
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inPs
      exact ProperCode.encode_names (kv i) key mem
  let ar := OperationExpressions.arities keys
  let meaning (i : Fin ar.length) := FiniteClients.prefixSub (keys.map ProperCode.meaning) i.val
  let form (i : Fin f) := (g i).lower keys (fg i)
  let point (i : Fin p) := (a i).lower keys (fa i)
  let out (c : Call fs p) := (form c.fn).bind (fun j => point (c.args j))
  have hk (c : Call fs p) : HasKind ctx (c.output v) .star :=
    StateTransition.vector_kind (fs c.fn).kind (fun i => kv (c.args i))
  have mapped (c : Call fs p) : ∃ h, out c = (ProperCode.encode (hk c)).lower keys h := by
    let args (s : Fin (fs c.fn).arity) := a (c.args s)
    have eq : (g c.fn).bind args = ProperCode.encode (hk c) :=
      ProperCode.call (fs c.fn).kind (fun s => kv (c.args s))
    have covers := (g c.fn).names_bind args (fg c.fn) (fun s => fa (c.args s))
    have after : (ProperCode.encode (hk c)).names ⊆ keys := eq ▸ covers
    exact ⟨after,((g c.fn).lower_bind args (fg c.fn) (fun s => fa (c.args s))).trans (lower_eq eq)⟩
  have restorePoint (i : Fin p) : Conv ((point i).eval meaning Fin.elim0) (v i) := by
    rw [show point i = (a i).lower keys (fa i) from rfl,Code.eval_lower]
    exact ProperCode.restore (kv i)
  have restoreCall (c : Call fs p) : Conv ((out c).eval meaning Fin.elim0) (c.output v) := by
    obtain ⟨h,eq⟩ := mapped c
    rw [eq,Code.eval_lower]
    exact ProperCode.restore (hk c)
  refine ⟨ar,meaning,?_,form,point,restorePoint,restoreCall,?_,?_⟩
  · intro i
    let j : Fin keys.length := ⟨i.val,by simpa [ar,OperationExpressions.arities] using i.isLt⟩
    have atIndex := FiniteClients.prefixSub_map_get ProperCode.meaning keys j
    simpa [meaning,j,ar,OperationExpressions.arities,List.get_eq_getElem,atIndex] using
      good (keys.get j) (List.get_mem _ j)
  · intro c d
    change Conv (c.output v) (d.output v) ↔ out c = out d
    constructor
    · intro hc
      obtain ⟨_,le⟩ := mapped c
      obtain ⟨_,ri⟩ := mapped d
      exact le.trans ((lower_eq ((ProperCode.encode_iff _ _).mpr hc)).trans ri.symm)
    · intro eq
      have l := restoreCall c
      rw [eq] at l
      exact l.sym.trans (restoreCall d)
  · intro c i
    change Conv (c.output v) (v i) ↔ out c = point i
    constructor
    · intro hc
      obtain ⟨_,le⟩ := mapped c
      exact le.trans (lower_eq ((ProperCode.encode_iff _ _).mpr hc))
    · intro eq
      have l := restoreCall c
      rw [eq] at l
      exact l.sym.trans (restorePoint i)

end FrontierResearch.Lowering.FiniteProperPresentation
