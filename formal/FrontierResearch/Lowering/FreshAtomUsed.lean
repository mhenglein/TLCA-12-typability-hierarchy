import FrontierResearch.Lowering.FreshAtom
import FrontierResearch.Lowering.MonomorphicExpansion
import FrontierResearch.Lowering.Representability

/-! The same linear example works with non-vacuous universal binders
in the term derivation, including all type arguments. -/
namespace FrontierResearch.Lowering.FreshAtomUsed
open Problem5 Problem5.Omega
open FreshAtom (unary linearPayload test)
open IdentityOperator (U)

/-- Inspect all universal subexpressions. Constructor lambdas may be constant. -/
def used : Ty → Bool
  | .var _ => true
  | .arr a b | .app a b => used a && used b
  | .abs _ a => used a
  | .all _ a => MonomorphicExpansion.uses 0 a && used a

/-- The six ordinary F₁ term rules with additional checks on every new type.
Conversion uses ordinary F₁ conversion, with checks at both typing endpoints. -/
inductive Checked : List Kind → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → F1.HasKind d a .star → used a = true → Checked d g (.var i) a
  | lam : F1.HasKind d a .star → used a = true → Checked d (a :: g) m b →
      Checked d g (.lam m) (.arr a b)
  | app : Checked d g f (.arr a b) → Checked d g u a → Checked d g (.app f u) b
  | gen : [F1.FirstKind k] → Checked (k :: d) (g.map (Ty.rename Nat.succ)) m b →
      used (.all k b) = true → Checked d g m (.all k b)
  | inst : Checked d g m (.all k b) → F1.HasKind d a k → used a = true →
      used (instantiate b a) = true → Checked d g m (instantiate b a)
  | conv : Checked d g m a → F1.Conv d .star a b → F1.HasKind d b .star →
      used b = true → Checked d g m b

theorem Checked.first (h : Checked d g m a) : F1.HasType d g m a := by
  induction h with
  | var l k _ => exact .var l k
  | lam k _ _ ih => exact .lam k ih
  | app _ _ l r => exact .app l r
  | gen _ _ ih => exact .gen ih
  | inst _ k _ _ ih => exact .inst ih k
  | conv _ c k _ ih => exact .conv ih c k

theorem Checked.result (h : Checked d g m a) : used a = true := by
  induction h with
  | var _ _ ok | gen _ ok | inst _ _ _ ok | conv _ _ _ ok => exact ok
  | lam _ ok _ ih => exact Bool.and_eq_true_iff.mpr ⟨ok,ih⟩
  | app _ _ l _ => exact (Bool.and_eq_true_iff.mp l).2

theorem old_rejected : used FreshAtom.scheme = false := by decide

private theorem kept (l : Checked d g m a) (r : Checked d g n b) :
    Checked d g (.app (.app Term.kestrel m) n) a := by
  have ka := F1.Boundary.typing_is_proper l.first
  have kb := F1.Boundary.typing_is_proper r.first
  exact .app (.app (.lam ka l.result (.lam kb r.result (.var rfl ka l.result))) l) r

private abbrev tri := Kind.arr .star (.arr .star unary)
private abbrev bind (t : Ty) := Ty.all unary (.arr t t)
private abbrev val (a : Ty) := Ty.app a U
private abbrev P (h b a : Ty) := Ty.app (.app (.app h (val b)) (val a)) (.app a (val b))
private abbrev S (h : Ty) := bind (bind (P h (.var 1) (.var 0)))

/-- H has three proper arguments. B and A are unary constructors. -/
def scheme := Ty.all tri (.arr (S (.var 2)) (S (.var 2)))

private abbrev third := Ty.abs .star (.abs .star (.abs .star (.var 0)))
private abbrev d0 := bind (.app (.var 0) (val (.var 1)))
private abbrev s0 := bind d0

/-- Under B and A, H₁ (B U) (A U) (A (B U)) introduces Z.
Under B the closing argument to the second y uses H₂. -/
private abbrev h1 := Ty.abs .star (.abs .star (.abs .star
  (bind (.arr (.var 3) (.arr (.var 2) (val (.var 0)))))))
private abbrev h2 := Ty.abs .star (.abs .star (.abs .star
  (.arr (val (.var 3)) (.arr (.var 2) (.var 1)))))
private abbrev row := Ty.arr (val (.var 2)) (.arr (val (.var 1)) (val (.var 0)))
private abbrev d2 := bind row
private abbrev s2 := bind d2
private abbrev s1 := bind s2

private theorem kY : F1.HasKind d scheme .star := Representability.infer_iff.mp rfl

private theorem cv0 : F1.Conv [unary,unary] .star (P third (.var 1) (.var 0))
    (.app (.var 0) (val (.var 1))) := by
  refine .trans (.app (.app (.beta (j := .arr .star unary) ?_ ?_ ?_) (.refl ?_)) (.refl ?_))
    (.trans (.app (.beta (j := unary) ?_ ?_ ?_) (.refl ?_)) (.beta ?_ ?_ ?_))
  all_goals exact Representability.infer_iff.mp rfl

private theorem cv1 : F1.Conv [unary,unary] .star (P h1 (.var 1) (.var 0)) d2 := by
  refine .trans (.app (.app (.beta (j := .arr .star unary) ?_ ?_ ?_) (.refl ?_)) (.refl ?_))
    (.trans (.app (.beta (j := unary) ?_ ?_ ?_) (.refl ?_)) (.beta ?_ ?_ ?_))
  all_goals exact Representability.infer_iff.mp rfl

private theorem cv2 : F1.Conv [unary,unary,unary] .star
    (P (h2.rename Nat.succ |>.rename Nat.succ) (.var 1) (.var 0)) row := by
  refine .trans (.app (.app (.beta (j := .arr .star unary) ?_ ?_ ?_) (.refl ?_)) (.refl ?_))
    (.trans (.app (.beta (j := unary) ?_ ?_ ?_) (.refl ?_)) (.beta ?_ ?_ ?_))
  all_goals exact Representability.infer_iff.mp rfl

private theorem eqBind (h : F1.Conv (unary :: d) .star a b) :
    F1.Conv d .star (bind a) (bind b) := .all (.arr h h)

private theorem atThird : Checked [] [scheme] (.var 0) (.arr s0 s0) := by
  have k : F1.HasKind [] third tri := Representability.infer_iff.mp rfl
  have cv := eqBind (eqBind cv0)
  have y : Checked [] [scheme] (.var 0) scheme := .var rfl kY rfl
  exact .conv (.inst y k rfl rfl) (.arr cv cv) (Representability.infer_iff.mp rfl) rfl

private theorem atFirst : Checked [] [scheme] (.var 0) (.arr s1 s1) := by
  have k : F1.HasKind [] h1 tri := Representability.infer_iff.mp rfl
  have cv := eqBind (eqBind cv1)
  have y : Checked [] [scheme] (.var 0) scheme := .var rfl kY rfl
  exact .conv (.inst y k rfl rfl) (.arr cv cv) (Representability.infer_iff.mp rfl) rfl

private theorem atSecond : Checked [unary] [scheme] (.var 0) (.arr s2 s2) := by
  have k : F1.HasKind [unary] h2 tri := Representability.infer_iff.mp rfl
  have cv := eqBind (eqBind cv2)
  have y : Checked [unary] [scheme] (.var 0) scheme := .var rfl kY rfl
  exact .conv (.inst y k rfl rfl) (.arr cv cv) (Representability.infer_iff.mp rfl) rfl

theorem self : Checked [] [scheme] (.app (.var 0) (.var 0)) s1 :=
  .app atFirst (.gen atSecond rfl)

/-- At fixed B, z : ∀A.A (B U) → A (B U). Give the operator occurrence
the constant family returning this very type. -/
theorem delta : Checked [] [scheme] (.app (.var 0) Term.selfApp) s0 := by
  have k : F1.HasKind [unary] d0 .star := Representability.infer_iff.mp rfl
  have z : Checked [unary] [d0,scheme] (.var 0) d0 := .var rfl k rfl
  have kc : F1.HasKind [unary] (.abs .star (d0.rename Nat.succ)) unary :=
    Representability.infer_iff.mp rfl
  have cv : F1.Conv [unary] .star
      (.app (.abs .star (d0.rename Nat.succ)) (val (.var 0))) d0 :=
    .beta (Representability.infer_iff.mp rfl) (Representability.infer_iff.mp rfl) k
  have fn : Checked [unary] [d0,scheme] (.var 0) (.arr d0 d0) :=
    .conv (.inst z kc rfl rfl) (.arr cv cv) (.arr k k) rfl
  have arg : Checked [] [scheme] Term.selfApp s0 := .gen (.lam k rfl (.app fn z)) rfl
  exact .app atThird arg

private abbrev c := Ty.abs .star U
private abbrev X := S (.var 2)
private abbrev D := bind (P (.var 1) c (.var 0))
private abbrev W := P (.var 0) c c

private theorem kc : F1.HasKind [tri] c unary := Representability.infer_iff.mp rfl
private theorem kd : F1.HasKind [tri] D .star := Representability.infer_iff.mp rfl
private theorem kx : F1.HasKind [tri] X .star := Representability.infer_iff.mp rfl
private theorem kw : F1.HasKind [tri] W .star := Representability.infer_iff.mp rfl

private theorem twice : Checked [tri] [X]
    (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) (.arr D D) := by
  have x : Checked [tri] [D,X] (.var 1) X := .var rfl kx rfl
  have f : Checked [tri] [D,X] (.var 1) (.arr D D) := .inst x kc rfl rfl
  exact .lam kd rfl (.app f (.app f (.var rfl kd rfl)))

private theorem inner : Checked [tri] [X] linearPayload (.arr D (.arr W W)) := by
  have x : Checked [tri] [W,D,X] (.var 2) X := .var rfl kx rfl
  have f : Checked [tri] [W,D,X] (.var 2) (.arr D D) := .inst x kc rfl rfl
  have z : Checked [tri] [W,D,X] (.var 1) D := .var rfl kd rfl
  have g : Checked [tri] [W,D,X] (.app (.var 2) (.var 1)) (.arr W W) :=
    .inst (.app f z) kc rfl rfl
  exact .lam kd rfl (.lam kw rfl (.app g (.var rfl kw rfl)))

theorem accepted : Checked [] [] (test linearPayload) s1 := by
  have x : Checked [tri] [X] (.var 0) X := .var rfl kx rfl
  have right := Checked.gen (k := tri) (g := []) (.lam kx rfl (kept x (kept twice inner))) rfl
  exact .app (.lam kY rfl (kept self delta)) right

theorem counterexample :
    (∃ t, Checked [] [] (test linearPayload) t) ∧
    ∀ (d : List Kind) (g : List Ty) (i : Nat) (t : Ty),
      g[0]? = some (.arr (.var i) (.var i)) → ¬ F1.HasType d g linearPayload t :=
  ⟨⟨_,accepted⟩,FreshAtom.counterexample.2⟩

end FrontierResearch.Lowering.FreshAtomUsed
