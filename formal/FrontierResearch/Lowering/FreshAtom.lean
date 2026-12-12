import FrontierResearch.Lowering.IdentityOperator
import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.RigidAtoms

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

open ConversionCore NormalInversion LookupNormalForm

private theorem elim_form
    (e : Elim d A t) :
    Conv A t ∨ ∃ q b, Conv A (.all q b) := by
  induction e with
  | base => exact .inl .refl
  | inst e hk ih =>
      rcases ih with same | universal
      · exact .inr ⟨_, _, same⟩
      · exact .inr universal
  | conv e cv hk ih =>
      rcases ih with same | universal
      · exact .inl (same.trans cv)
      · exact .inr universal

private theorem elim_arrow_parts
    (e : Elim d (.arr (.var i) (.var i)) (.arr a b)) :
    Conv (.var i) a ∧ Conv (.var i) b := by
  rcases elim_form e with same | universal
  · exact RigidAtoms.conv_arr_parts same
  · rcases universal with ⟨q, b, cv⟩
    exact (arrow_not_all cv).elim

private theorem lookup_arrow_parts
    (h : HasType d g (.var j) (.arr a b))
    (look : g[j]? = some (.arr (.var i) (.var i))) :
    Conv (.var i) a ∧ Conv (.var i) b := by
  cases LookupNormalForm.of_hasType h rfl look with
  | gen inner cv hk =>
      exact (arrow_not_all cv.sym).elim
  | elim e =>
      exact elim_arrow_parts e

/-- An atomic endomorphism cannot take a second argument. -/
private theorem call_impossible
    (h : HasType d g
      (.app (.app (.var j) u) v) t)
    (look : g[j]? = some (.arr (.var i) (.var i))) : False := by
  obtain ⟨a, b, fn, arg⟩ := ApplicationResultRead.operands h
  obtain ⟨u, v, op, arg0, read⟩ := ApplicationResultRead.at_arrow.mp fn
  have parts := lookup_arrow_parts op look
  have noV : IdentityDomain.NoUniversal v := by
    intro q b cv
    exact (LookupHeads.rigid_not_all
      (.var : LookupHeads.Rigid (.var i)) (parts.2.trans cv)).elim
  have noTarget : IdentityDomain.NoUniversal (.arr a b) :=
    fun q c cv => arrow_not_all cv
  have result : Conv v (.arr a b) :=
    IdentityDomain.lookup_conv_of_no_universal read rfl noV noTarget
  exact (LookupHeads.rigid_not_arrow
    (.var : LookupHeads.Rigid (.var i)) (parts.2.trans result)).elim

/-- Open a lambda even when the result type is unspecified. -/
private theorem lambda_body (h : HasType d g m t) (eq : m = .lam b) :
    ∃ a c, HasKind d a .star ∧ HasType d (a :: g) b c := by
  induction h generalizing b with
  | var | app => cases eq
  | lam k src =>
    cases eq
    exact ⟨_, _, k, src⟩
  | @gen q d g _ _ _ ih =>
    obtain ⟨a, c, k, hb⟩ := ih eq
    have fill : LocalSubstitution.Valid (q :: d) d
        (FiniteClients.oneSub (SpliceOmega.filler q)) :=
      LocalSubstitution.single_valid (SpliceOmega.filler_kind d q)
    have opened := PointwiseSource.substitute_types hb fill
    rw [List.map_cons, SpliceOmega.reopen] at opened
    exact ⟨_, _, LocalKinding.kind_subst k fill, opened⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih eq

theorem impossible
    (look : g[0]? = some (.arr (.var i) (.var i)))
    (h : HasType d g payload t) : False := by
  obtain ⟨a, c, ka, body⟩ := lambda_body h rfl
  exact call_impossible body (by simpa using look)

theorem linear_impossible
    (look : g[0]? = some (.arr (.var i) (.var i)))
    (h : HasType d g linearPayload t) : False := by
  obtain ⟨a, c, ka, outer⟩ := lambda_body h rfl
  obtain ⟨b, c', kb, body⟩ := lambda_body outer rfl
  exact call_impossible body (by simpa using look)

/-- The closed test succeeds, although no declaration at a fresh atom works. -/
theorem counterexample :
    F1.Typable (test linearPayload) ∧
    ∀ (d : List Kind) (g : List Ty) (i : Nat) (t : Ty),
      g[0]? = some (.arr (.var i) (.var i)) → ¬ F1.HasType d g linearPayload t :=
  ⟨⟨[],[],_,trivial,by simp,linear_accepted⟩,
   fun _ _ _ _ look h => linear_impossible look (F1.Embedding.hasType_embed h)⟩

end FrontierResearch.Lowering.FreshAtom
