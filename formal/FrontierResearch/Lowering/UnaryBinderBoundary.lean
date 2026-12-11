import FrontierResearch.Lowering.ProperCode

/-! A boundary for extending the proper-input representation to a unary
constructor argument. Both probes are closed monomorphic functions. -/
namespace FrontierResearch.Lowering.UnaryBinderBoundary
open Problem5 Problem5.Omega CanonicalCuts OperationExpressions

private def shape (paired : Bool) (x : Ty) := if paired then Ty.arr x x else x

/-- Identity or duplication of one proper type. -/
def input (duplicate : Bool) : Ty := .abs .star (shape duplicate (.var 0))

/-- F is only used fully applied, at the variable X bound by the universal. -/
def body (paired : Bool) : Ty := .all .star (shape paired (.app (.var 1) (.var 0)))

def output (paired duplicate : Bool) : Ty := .all .star (shape paired (shape duplicate (.var 0)))

private theorem shape_kind (p : Bool) (k : F1.HasKind d x .star) : F1.HasKind d (shape p x) .star := by
  cases p
  · exact k
  · exact .arr k k

theorem input_kind (d : Bool) : F1.HasKind [] (input d) Rigid.unary :=
  .abs (shape_kind d (.var rfl))

theorem body_kind (p : Bool) : F1.HasKind [Rigid.unary] (body p) .star :=
  .all (shape_kind p (.app (.var rfl) (.var rfl)))

theorem output_kind (p d : Bool) : F1.HasKind [] (output p d) .star :=
  .all (shape_kind p (shape_kind d (.var rfl)))

/-- Keep the proper quantifier in the F₁ expression. Both substitutions
then recover their exact endpoints even though the query uses its bound X. -/
theorem specialize (p d : Bool) :
    F1.Conv [] .star (instantiate (body p) (input d)) (output p d) := by
  apply ConversionReflection.reflect_conv (F1.Boundary.kind_instantiate (body_kind p) (input_kind d))
    (output_kind p d)
  cases p <;> cases d <;> first | exact .all .beta | exact .all (.arr .beta .beta)

theorem source (p : Bool) : HasKind [] (.abs Rigid.unary (body p)) Rigid.high :=
  .abs (F1.Embedding.hasKind_embed (body_kind p))

theorem evaluates (p d : Bool) : Conv (.app (.abs Rigid.unary (body p)) (input d)) (output p d) :=
  Conv.beta.trans (F1.Embedding.conv_embed (specialize p d))

theorem inhabited (d : Bool) : F1.HasType [] [] (.lam (.var 0)) (output true d) := by
  have k := shape_kind d (show F1.HasKind [.star] (.var 0) .star from .var rfl)
  exact .gen (.lam k (.var rfl k))

private def opShape (p : Bool) (t : Operation) := if p then Operation.arr t t else t

def outputName (p d : Bool) : Operation := .all .star (opShape p (opShape d (.bound 0)))

theorem output_cut (p d : Bool) :
    (extract [] [] (output p d)).operation = outputName p d ∧ (extract [] [] (output p d)).children = [] := by
  cases p <;> cases d <;> decide

/-- The natural proposed extension: a first-order expression may use fixed
operation symbols and a distinguished unary query at any proper expression. -/
inductive Template : Nat → Type where
  | name (op : Operation) (arity : Nat) : Template arity
  | ap : Template (k+1) → Template 0 → Template k
  | query : Template 0 → Template 0

def Template.run (d : Bool) : Template k → Code 0 k
  | .name op k => .name op k
  | .ap f x => .ap (f.run d) (x.run d)
  | .query x => if d then node (.arr .hole .hole) [x.run d,x.run d] else x.run d

private theorem fixed_root (e : Template 0) (a b : Operation)
    (left : e.run false = .name a 0) (right : e.run true = .name b 0) : a = b := by
  cases e with
  | name op => cases left; cases right; rfl
  | ap f x => cases left
  | query x => cases right

/-- No such expression gives both canonical names. This holds also in the
paired variant, whose two distinct output types are inhabited by the identity. -/
theorem no_template (p : Bool) :
    ¬ ∃ e : Template 0, e.run false = .name (outputName p false) 0 ∧
      e.run true = .name (outputName p true) 0 := by
  rintro ⟨e,l,r⟩
  have apart : outputName p false ≠ outputName p true := by cases p <;> decide
  exact apart (fixed_root e _ _ l r)

private theorem normal_output (p d : Bool) : ConversionNormal.BetaNormal (output p d) := by
  cases p <;> cases d <;> exact (ConversionKeys.isNormal_iff _).mp (by decide)

theorem output_code (p d : Bool) :
    ProperCode.encode (F1.Embedding.hasKind_embed (output_kind p d)) = .name (outputName p d) 0 := by
  let k := F1.Embedding.hasKind_embed (output_kind p d)
  let v : ArrowObservationAlgebra.Value [] := ⟨output p d,k,normal_output p d⟩
  have same : ArrowObservationAlgebra.ofKind k = v := ProperInputs.value_ext
    (ObserverPairs.same_normal (ArrowObservationAlgebra.ofKind k).normal (normal_output p d)
      (ArrowObservationAlgebra.toNormal k).sym)
  change ProperCode.value (n := 0) (ArrowObservationAlgebra.ofKind k) = _
  rw [same]
  change RecursiveCuts.compile [] 0 (output p d) k = _
  rw [RecursiveCuts.compile_ground_node]
  cases p <;> cases d <;> rfl

/-- Directly tests the code for the original higher-kind application. -/
theorem no_source_template (p : Bool) :
    ¬ ∃ e : Template 0, ∀ d, e.run d = ProperCode.encode
      (HasKind.app (source p) (F1.Embedding.hasKind_embed (input_kind d))) := by
  rintro ⟨e,atInput⟩
  have ends (d : Bool) : e.run d = .name (outputName p d) 0 :=
    (atInput d).trans (((ProperCode.encode_iff _ _).mpr (evaluates p d)).trans (output_code p d))
  exact no_template p ⟨e,ends false,ends true⟩

end FrontierResearch.Lowering.UnaryBinderBoundary
