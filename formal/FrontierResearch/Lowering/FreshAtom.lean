import FrontierResearch.Lowering.IdentityOperator
import FrontierResearch.Lowering.NormalSpine

/-! A counterexample to transferring the *raw context* of Dudenhefner
(2021), Lemma 17, from System F to unrestricted F₁. -/
namespace FrontierResearch.Lowering.FreshAtom
open Problem5 Problem5.Omega
open IdentityOperator (U)

/-- The variable x has index 1 below z. -/
def payload := Term.lam (.app (.app (.var 1) (.var 0)) (.var 0))

/-- Each binder and the free variable occur exactly once. -/
def linearPayload := Term.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0)))

private def keep (m n : Term) := Term.app (.app Term.kestrel m) n
private def twice := Term.lam (.app (.var 1) (.app (.var 1) (.var 0)))

/-- (λy. K (y y) (y Δ)) (λx. K x (K (λz. x (x z)) m)), with m in x's scope. -/
def test (m : Term) := Term.app
  (.lam (keep (.app (.var 0) (.var 0)) (.app (.var 0) Term.selfApp)))
  (.lam (keep (.var 0) (keep twice m)))

private theorem kept (l : F1.HasType d g m a) (r : F1.HasType d g n b) :
    F1.HasType d g (keep m n) a :=
  .app (.app (.lam (F1.Boundary.typing_is_proper l)
    (.lam (F1.Boundary.typing_is_proper r) (.var rfl (F1.Boundary.typing_is_proper l)))) l) r

abbrev unary := Kind.arr .star .star
private abbrev bot := Ty.all .star (.var 0)
abbrev poly (a : Ty) := Ty.all .star (.arr a a)
abbrev obs (h : Ty) := Ty.app h (.var 0)
abbrev family (h : Ty) := poly (poly (obs h))

/-- ∀H.S(H) → S(H), where S(H) = ∀b.D(H) → D(H)
and D(H) = ∀a.H a → H a. In the innermost scope H has index 2. -/
def scheme := Ty.all unary (.arr (family (.var 2)) (family (.var 2)))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)
private theorem ks : F1.HasKind d (poly U) .star := .all (.arr ku ku)
private theorem kt : F1.HasKind d (poly (poly U)) .star := .all (.arr ks ks)
private theorem kh : F1.HasKind d scheme .star := by
  have q : F1.HasKind (unary :: d) (family (.var 2)) .star :=
    .all (.arr (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
      (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))))
  exact .all (.arr q q)

/-- Specializing H to the identity gives D(H) = U. -/
private theorem atId (h : F1.HasType d g m scheme) :
    F1.HasType d g m (.arr (poly U) (poly U)) := by
  have k : F1.HasKind d (.abs .star (.var 0)) unary := .abs (.var rfl)
  have cv : F1.Conv (.star :: .star :: d) .star (obs (.abs .star (.var 0))) (.var 0) :=
    .beta (.var rfl) (.var rfl) (.var rfl)
  have v := F1.Conv.all (q := .star) (.arr (.all (.arr cv cv)) (.all (.arr cv cv)))
  exact .conv (.inst h k) (.arr v v) (.arr ks ks)

/-- Specializing H to the constant U gives D(H) = S(id). -/
private theorem atConst (h : F1.HasType d g m scheme) :
    F1.HasType d g m (.arr (poly (poly U)) (poly (poly U))) := by
  have k : F1.HasKind d (.abs .star U) unary := .abs ku
  have cv : F1.Conv (.star :: .star :: d) .star (obs (.abs .star U)) U :=
    .beta ku (.var rfl) ku
  have v := F1.Conv.all (q := .star) (.arr (.all (.arr cv cv)) (.all (.arr cv cv)))
  exact .conv (.inst h k) (.arr v v) (.arr kt kt)

/-- The two occurrences in y y read the *same* declaration at different constructors. -/
theorem self : F1.HasType [] [scheme] (.app (.var 0) (.var 0)) (poly (poly U)) :=
  .app (atConst (.var rfl kh)) (.gen (atId (.var rfl kh)))

theorem delta : F1.HasType [] [scheme] (.app (.var 0) Term.selfApp) (poly U) := by
  have arg : F1.HasType [] [scheme] Term.selfApp (poly U) := by
    apply F1.HasType.gen
    apply F1.HasType.lam ku
    have z : F1.HasType [.star] [U,scheme] (.var 0) U := .var rfl ku
    exact .app (.inst z ku) z
  exact .app (atId (.var rfl kh)) arg

/-- D(H) in the context containing H. -/
abbrev D := poly (obs (.var 1))
/-- S(H) in the same context. -/
abbrev S := family (.var 2)
private theorem kd : F1.HasKind [unary] D .star :=
  .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))
private theorem kS : F1.HasKind [unary] S .star :=
  .all (.arr (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
    (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))))

private theorem both : F1.HasType [unary] [S] twice (.arr D D) := by
  have x : F1.HasType [unary] [D,S] (.var 1) (.arr D D) :=
    .inst (.var rfl kS) kb
  exact .lam kd (.app x (.app x (.var rfl kd)))

/-- z : ⊥ supplies D(H) first and H ⊥ at the second use. -/
private theorem inner : F1.HasType [unary] [S] payload (.arr bot (.app (.var 0) bot)) := by
  have x : F1.HasType [unary] [bot,S] (.var 1) (.arr D D) := .inst (.var rfl kS) kb
  have z : F1.HasType [unary] [bot,S] (.var 0) bot := .var rfl kb
  have zh : F1.HasType [unary] [bot,S] (.var 0) (.app (.var 0) bot) := by
    have o : F1.HasKind [unary] (.app (.var 0) bot) .star := .app (.var rfl) kb
    exact .inst z o
  have xd : F1.HasType [unary] [bot,S] (.app (.var 1) (.var 0)) D := .app x (.inst z kd)
  have fn : F1.HasType [unary] [bot,S] (.app (.var 1) (.var 0))
      (.arr (.app (.var 0) bot) (.app (.var 0) bot)) := .inst xd kb
  exact .lam kb (.app fn zh)

/-- This version needs no bottom assumption. Give z type D(H) and w type H U. -/
theorem linear_inner : F1.HasType [unary] [S] linearPayload
    (.arr D (.arr (.app (.var 0) U) (.app (.var 0) U))) := by
  have o : F1.HasKind [unary] (.app (.var 0) U) .star := .app (.var rfl) ku
  have x : F1.HasType [unary] [.app (.var 0) U,D,S] (.var 2) (.arr D D) :=
    .inst (.var rfl kS) ku
  have xd : F1.HasType [unary] [.app (.var 0) U,D,S] (.app (.var 2) (.var 1)) D :=
    .app x (.var rfl kd)
  have fn : F1.HasType [unary] [.app (.var 0) U,D,S] (.app (.var 2) (.var 1))
      (.arr (.app (.var 0) U) (.app (.var 0) U)) := .inst xd ku
  exact .lam kd (.lam o (.app fn (.var rfl o)))

/-- One scheme works for the test with any such open payload. -/
theorem lift (h : F1.HasType [unary] [S] m a) :
    F1.HasType [] [] (test m) (poly (poly U)) := by
  have supplied : F1.HasType [] [] (.lam (keep (.var 0) (keep twice m))) scheme :=
    .gen (.lam kS (kept (.var rfl kS) (kept both h)))
  exact .app (.lam kh (kept self delta)) supplied

theorem accepted : F1.HasType [] [] (test payload) (poly (poly U)) := lift inner

theorem linear_accepted : F1.HasType [] [] (test linearPayload) (poly (poly U)) :=
  lift linear_inner

end FrontierResearch.Lowering.FreshAtom
