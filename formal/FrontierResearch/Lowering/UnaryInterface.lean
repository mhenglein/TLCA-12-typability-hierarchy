import FrontierResearch.Lowering.ConstructorSource
import FrontierResearch.Lowering.ApplicationDependency

/-! A fixed first-order declaration serves any number of clients of an
operator which observes its constructor at two proper types. -/
namespace FrontierResearch.Lowering.UnaryInterface

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads

/-- Evaluate one unary constructor at two tests and form the function type
from the first observation to the second. -/
def pair (k a b : Ty) := Ty.arr (.app k a) (.app k b)

/-- Quantify over the constructor used by the function. -/
def operator (a b r : Ty) := Ty.all Rigid.unary
  (.arr (pair (.var 0) (a.rename Nat.succ) (b.rename Nat.succ)) (r.rename Nat.succ))

/-- The source's operand has its own two declared endpoints. -/
def requested (a b r x y : Ty) := Ty.arr (operator a b r) (.arr (.arr x y) r)

/-- Pick a single constructor K and hand both of its observations to the operator. -/
def atConstructor (k a b r : Ty) :=
  requested a b r (.app k a) (.app k b)

private abbrev params := [Rigid.unary,Kind.star,.star,.star]

/-- ∀R B A K. (∀G. (G A → G B) → R) → (K A → K B) → R. -/
def declaration := quantify params (atConstructor (.var 0) (.var 1) (.var 2) (.var 3))

private theorem op_kind (ka : F1.HasKind d a .star) (kb : F1.HasKind d b .star)
    (kr : F1.HasKind d r .star) : F1.HasKind d (operator a b r) .star := by
  have shift {z} (h : F1.HasKind d z .star) : F1.HasKind (Rigid.unary :: d) (z.rename Nat.succ) .star :=
    F1.Boundary.kind_rename h (fun look => by simpa using look)
  have op : F1.HasKind (Rigid.unary :: d) (.var 0) Rigid.unary := .var rfl
  exact .all (.arr (.arr (.app op (shift ka)) (.app op (shift kb))) (shift kr))

theorem supplier : F1.HasType [] [] (F1.Q010.numeral 1) declaration := by
  have hk : F1.HasKind params (.var 0) Rigid.unary := .var rfl
  have ha : F1.HasKind params (.var 1) .star := .var rfl
  have hb : F1.HasKind params (.var 2) .star := .var rfl
  have hr : F1.HasKind params (.var 3) .star := .var rfl
  let ko := op_kind ha hb hr
  let kx := F1.HasKind.arr (.app hk ha) (.app hk hb)
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam ko
  apply F1.HasType.lam kx
  exact .app (.inst (.var (i := 1) rfl ko) hk) (.var (i := 0) rfl kx)

/-- An unrestricted K can specialize this same F₁ declaration in Fω.
Neither the outer kinds nor the syntax of K, A, B and R is restricted. -/
theorem original_lookup (hk : HasKind outer k Rigid.unary) (ha : HasKind outer a .star)
    (hb : HasKind outer b .star) (hr : HasKind outer r .star) :
    HasType [] [declaration] (.var 0) (quantify outer (atConstructor k a b r)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  apply close_over kp
  have args : Arguments outer params [k,a,b,r] := .cons hk (.cons ha (.cons hb (.cons hr .nil)))
  exact args.apply (b := atConstructor (.var 0) (.var 1) (.var 2) (.var 3))
    (.var (i := 0) (g := [declaration]) rfl (ProducersSyntax.omega_closed kp))

/-- The same closed F₁ type serves every actual proper first-order demand,
including independently open callers and infinite collections of demands. -/
theorem all_clients (hk : HasKind outer k Rigid.unary) (ha : HasKind outer a .star)
    (hb : HasKind outer b .star) (hr : HasKind outer r .star)
    (eqX : Conv (.app k a) x) (eqY : Conv (.app k b) y)
    (kx : HasKind outer x .star) (ky : HasKind outer y .star) :
    HasType [] [] (F1.Q010.numeral 1) (quantify outer (requested a b r x y)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (requested a b r x y)] (.var 0) t →
        F1.HasType d [declaration] (.var 0) t := by
  have link := original_lookup hk ha hb hr
  have kop := LocalTrace.left (LocalKinding.proper (open_prefix
    ((ApplicationDependency.of_lookup supplier link).1)))
  have target := quantify_kind (HasKind.arr kop (.arr (.arr kx ky) hr))
  exact ApplicationDependency.of_lookup supplier (.conv link
    (quantify_conv outer (.arr .refl (.arr (.arr eqX eqY) .refl))) target)

end FrontierResearch.Lowering.UnaryInterface
