import FrontierResearch.Lowering.IdentitySchemes
import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.VariableSpine

/-! Recover a shared declaration when a beta reduction inserted several copies
of one argument. In a simple typing, each copy of the closed identity has type
A → A for some A. A single polymorphic declaration supplies all those types. -/
namespace FrontierResearch.Lowering.SharedIdentity

open Problem5 Problem5.Omega NormalProducer Subject
open ObserverPairs NormalSpine

/-- Replace terms in a simultaneous substitution by their original variables.
The premise supplies each simple lookup type from the same target context. -/
private theorem restore (b : Term) {s : Nat → Term} {g ctx : List Ty}
    (look : ∀ i {t}, Simple d g (s i) t → F1.HasType d ctx (.var i) t)
    (h : Simple d g (Subject.subst s b) t) : F1.HasType d ctx b t := by
  induction b generalizing s g ctx t with
  | var i => exact look i h
  | app f u ihf ihu =>
    cases h with
    | app fn arg => exact .app (ihf look fn) (ihu look arg)
  | lam b ih =>
    cases h with
    | @lam a _ _ _ _ ka body =>
      apply F1.HasType.lam ka
      apply ih (s := Subject.lift s) _ body
      intro i t inserted
      cases i with
      | zero =>
        cases inserted with
        | var lookup _ kind => exact .var lookup kind
      | succ i =>
        have before : Simple d g (s i) t :=
          LinearExpansion.simple_unrename (s i) (r := Nat.succ) (g := a :: g)
            (fun _ => by simp) inserted
        exact SubjectPreservation.typing_weaken_head (look i before) a

/-- One declaration P suffices whenever the argument takes P and a variable
of type P can take each simple type demanded of a copy of the argument. -/
theorem expand {b u : Term} (kp : F1.HasKind d p .star) (arg : F1.HasType d g u p)
    (use : ∀ {a}, Simple d g u a → F1.HasType d (p :: g) (.var 0) a)
    (reduct : Simple d g (Subject.inst b u) t) :
    F1.HasType d g (.app (.lam b) u) t := by
  apply F1.HasType.app (F1.HasType.lam kp ?_) arg
  apply restore b (s := Subject.one u) _ reduct
  intro i a h
  cases i with
  | zero => exact use h
  | succ i =>
    cases h with
    | var lookup _ kind => exact .var (by simpa using lookup) kind

private theorem unit_kind (d : List Kind) : F1.HasKind d Rigid.unitTy .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem identity_unit (d : List Kind) (g : List Ty) :
    F1.HasType d g Term.identity Rigid.unitTy :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- The simple typing rules force the result of a typed identity to be
an arrow with literally equal endpoints. The lookup can instantiate at
that endpoint even when another occurrence chooses a different type. -/
theorem identity_instance (h : Simple d g Term.identity t) :
    F1.HasType d (Rigid.unitTy :: g) (.var 0) t := by
  cases h with
  | lam _ ka body =>
    cases body with
    | var lookup _ _ =>
      simp at lookup
      cases lookup
      exact .inst (.var rfl (unit_kind d)) ka

theorem identity_beta (reduct : Simple d g (Subject.inst b Term.identity) t) :
    F1.HasType d g (.app (.lam b) Term.identity) t :=
  expand (unit_kind d) (identity_unit d g) identity_instance reduct

/-- The parameter of the outer redex may occur any number of times. Each
lambda inside its body must use its own parameter exactly once. -/
theorem ordinary (body : LinearNormal.Linear b) (og : OrdinaryCtx g)
    (kg : ProperCtx d g) (src : HasType d g (.app (.lam b) Term.identity) t)
    (ot : Ordinary t) : F1.HasType d g (.app (.lam b) Term.identity) t := by
  have lin : LinearNormal.Linear (Subject.inst b Term.identity) := by
    apply LinearNormal.linear_subst b body
    rintro (_ | i)
    · exact ⟨rfl,trivial⟩
    · trivial
  have typed := SpliceOmega.typing_steps src kg (.cons (.beta b Term.identity) (.refl _))
  exact identity_beta (LinearNormal.ordinary lin og kg typed ot)



/-- A left-associated chain of n + 1 occurrences of the same variable. -/
def copies : Nat → Term
  | 0 => .var 0
  | n + 1 => .app (copies n) (.var 0)

def chain (n : Nat) : Term :=
  .app (.lam (.app (copies n) (.var 2))) Term.identity

theorem copies_count (n : Nat) : FixedOperator.occurrences 0 (copies n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, FixedOperator.occurrences, ih]

private theorem simple_id (hw : Ordinary a) (hk : F1.HasKind d a .star) :
    Simple d g Term.identity (.arr a a) :=
  .lam hw hk (.var rfl hw hk)

private theorem copies_reduct (n : Nat) (oa : Ordinary a) (ka : F1.HasKind d a .star) :
    Simple d g (Subject.inst (copies n) Term.identity) (.arr a a) := by
  induction n generalizing a with
  | zero => exact simple_id oa ka
  | succ n ih => exact .app (ih (.arr oa oa) (.arr ka ka)) (simple_id oa ka)

/-- The same declaration supplies all the function and argument positions
of z z … z, even as their simple types in the reduct grow with n. -/
theorem chain_first (n : Nat) : F1.HasType Splice.D Splice.G (chain n) Splice.X := by
  apply identity_beta
  have kx : F1.HasKind Splice.D Splice.X .star := .var rfl
  exact .app (copies_reduct n .var kx) (.var rfl .var kx)

/-- Lookup at the polymorphic identity declaration preserves convertible
arrow endpoints under arbitrary Fω instantiation. -/
theorem lookup_endpoints (atU : g[i]? = some Rigid.unitTy)
    (h : HasType d g (.var i) (.arr a b)) : Conv a b :=
  IdentitySchemes.unit_endpoints atU h

/-- U and U → U are both inhabited. The identity sends a polymorphic identity
to one of its own instances, whereas a variable declared at U cannot take
that same asymmetric arrow. The redex succeeds using the asymmetric declaration. -/
theorem asymmetric_control :
    let u := Rigid.unitTy
    let t := Ty.arr u (.arr u u)
    F1.HasType [] [] Term.identity t ∧
    F1.HasType [] [] (.app Term.identity Term.identity) t ∧
    ¬ HasType [] [u] (.var 0) t := by
  dsimp only
  have ku := unit_kind []
  have kt := F1.HasKind.arr ku (.arr ku ku)
  have typed : F1.HasType [] [] Term.identity (.arr Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy)) :=
    .lam ku (.inst (.var rfl ku) ku)
  refine ⟨typed, .app (.lam kt (.var rfl kt)) typed, ?_⟩
  intro bad
  exact NormalInversion.arrow_not_all (lookup_endpoints (by rfl) bad).sym

end FrontierResearch.Lowering.SharedIdentity
