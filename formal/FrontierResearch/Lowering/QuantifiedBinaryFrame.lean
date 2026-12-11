import FrontierResearch.Lowering.BinaryPresentation
import FrontierResearch.Lowering.BinaryArrowWitness

/-! A single declaration for all crossed binary computations wrapped in any
unary operation. The operation may use its argument underneath a quantifier. -/
namespace FrontierResearch.Lowering.QuantifiedBinaryFrame
open Problem5 Problem5.Omega BinaryPresentation BinaryRepresentations OpenObservations FiniteClients

private abbrev ar := [0,0,0,0,1]
private abbrev Gnd := Expr ar 0 0
private abbrev Bin := Expr ar 2 0

private def sq {n} (a : Expr ar n 0) := Expr.arr a a
private def box {n} (a : Expr ar n 0) : Expr ar n 0 := .ap (Expr.op (arities := ar) 4) a
private def left : Bin := box (.arr (.arg 1) (sq (.arg 0)))
private def right : Bin := box (.arr (sq (.arg 1)) (.arg 0))

private def cells (u t v w : α) (dup : α → α) (out : α → α → α) (i : Fin 14) : α :=
  [dup u,t,dup v,w,u,dup t,v,dup w,dup u,t,dup v,w,out u t,out v w].get i

def row : Fin 14 → Gnd :=
  cells (Expr.op (arities := ar) 0) (Expr.op (arities := ar) 1) (Expr.op (arities := ar) 2) (Expr.op (arities := ar) 3) sq (fun a b => box (.arr (sq a) (sq b)))

def original (k u t v w : Ty) : Ty :=
  BinaryRepresentations.body (cells u t v w (fun a => .arr a a)
    (fun a b => .app k (.arr (.arr a a) (.arr b b))))

private theorem computed : Agrees row left right := ⟨rfl,rfl,rfl,rfl⟩

/-- The four proper inputs vary independently. The same declaration also
works for every meaning of k, in every outer kind context. -/
theorem family (ku : HasKind outer u .star) (kt : HasKind outer t .star)
    (kv : HasKind outer v .star) (kw : HasKind outer w .star) (kk : HasKind outer k Rigid.unary) :
    F1.HasType [] [] (F1.Q010.numeral 1) (declaration row) ∧
      HasType [] [declaration row] (.var 0) (quantify outer (original k u t v w)) ∧
      ∀ {d z}, F1.FirstContext d → F1.HasKind d z .star →
        HasType d [quantify outer (original k u t v w)] (.var 0) z →
        F1.HasType d [declaration row] (.var 0) z := by
  let dups (a : Ty) := Ty.arr a a
  let out (a b : Ty) := Ty.app k (.arr (dups a) (dups b))
  let src := cells u t v w dups out
  have atKind (i : Fin 14) : HasKind outer (src i) .star := by
    have h (a b : Ty) (ha : HasKind outer a .star) (hb : HasKind outer b .star) :
        HasKind outer (out a b) .star := .app kk (.arr (.arr ha ha) (.arr hb hb))
    have each : ∀ x ∈ [dups u,t,dups v,w,u,dups t,v,dups w,dups u,t,dups v,w,out u t,out v w],
        HasKind outer x .star := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro x hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | assumption | apply HasKind.arr <;> assumption | apply h <;> assumption
    exact each _ (List.get_mem [dups u,t,dups v,w,u,dups t,v,dups w,dups u,t,dups v,w,out u t,out v w] i)
  have args : DomainHeads.Arguments outer (signature ar) [u,t,v,w,k] :=
    .cons ku (.cons kt (.cons kv (.cons kw (.cons kk .nil))))
  apply BinaryPresentation.uniform atKind row left right computed args
  intro i
  obtain ⟨i,hi⟩ := i
  change i < 14 at hi
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .refl

/-- An intrinsically first-order frame which puts its input under a fresh binder. -/
def quantified : Ty := .abs .star (.all .star (.arr (.var 1) (.var 0)))

theorem quantified_kind : F1.HasKind d quantified Rigid.unary :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

/-- The arrow-only fresh test rejects the normal body of the left witness
for this frame. The family theorem above still applies to this computation. -/
theorem beneath_forall : BinaryArrowWitness.accepts
    (.all .star (.arr (.arr (.var 2) (.arr (.var 1) (.var 1))) (.var 0))) = false := by decide

end FrontierResearch.Lowering.QuantifiedBinaryFrame
