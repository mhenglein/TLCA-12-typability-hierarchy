import FrontierResearch.Lowering.NonErasingControl
import FrontierResearch.Lowering.Splice
import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.SpliceFirst

/-! A fixed identity operand is a faithful non-erasing wrapper.

For an open source `m`, the term `SingleRedex.single (I m)` has one normal
lambda head and the fixed trailing operand `I`.  The initial term has exactly
one syntactic beta-redex.  Reducing that guard exposes `I m`, and the last
identity step returns the original `m`.  Thus an exact F₁ judgment for this
test is equivalent to the same judgment for `m`; the head is normal and is
non-erasing when `m` is.

The universal equivalence below is for Q056 in the fixed context `y:B, x:A`.
It does not claim the full TLCA #12 collapse: the source assumptions still
quantify over the chosen term and its exact Fω judgment. -/
namespace FrontierResearch.Lowering.RelevantIdentity

open Problem5 Problem5.Omega Subject
open SingleRedex NonErasingControl Splice ConversionCore

private abbrev D : List Kind := Splice.D
private abbrev G : List Ty := Splice.G
private abbrev X : Ty := Splice.X
private abbrev Y : Ty := Splice.Y

private abbrev idType : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem first_id_kind : F1.HasKind d idType .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem omega_identity (d : List Kind) (g : List Ty) :
    HasType d g Term.identity idType :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem first_identity (d : List Kind) (g : List Ty) :
    F1.HasType d g Term.identity idType :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem first_identity_at (d : List Kind) (g : List Ty) (a : Ty)
    (ha : F1.HasKind d a .star) :
    F1.HasType d g Term.identity (.arr a a) := by
  simpa [idType, instantiate, Ty.subst, liftSub, tySR, tyIdentity] using
    (F1.HasType.inst (first_identity d g) ha)

private theorem omega_identity_at (d : List Kind) (g : List Ty) (a : Ty)
    (ha : HasKind d a .star) :
    HasType d g Term.identity (.arr a a) := by
  simpa [idType, instantiate, Ty.subst, liftSub, tySR, tyIdentity] using
    (HasType.inst (omega_identity d g) ha)

/-! The guard preserves the use of an original variable. The fresh shared
argument may be added at applications, but it does not remove an occurrence
whose index was already present. -/
private theorem uses_guard_of (m : Term) (r : Nat) (ren : Nat → Nat) (i : Nat)
    (h : uses i m = true) :
    uses (ren i) (SingleRedex.guard r ren m) = true := by
  induction m generalizing r ren i with
  | var j =>
      simp only [uses, SingleRedex.guard, beq_iff_eq] at h ⊢
      exact h ▸ rfl
  | lam b ih =>
      simp only [uses, SingleRedex.guard] at h ⊢
      exact ih (r := r + 1) (ren := upRen ren) (i := i + 1) h
  | app f u ihf ihu =>
      simp only [uses, SingleRedex.guard, Bool.or_eq_true, beq_iff_eq] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inr (ihf (r := r) (ren := ren) (i := i) h))
      · exact Or.inr (ihu (r := r) (ren := ren) (i := i) h)

private theorem guard_nonErasing_of (m : Term) (r : Nat) (ren : Nat → Nat)
    (h : nonErasing m = true) :
    nonErasing (SingleRedex.guard r ren m) = true := by
  induction m generalizing r ren with
  | var => rfl
  | lam b ih =>
      simp only [SingleRedex.guard, nonErasing, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih (r := r + 1) (ren := upRen ren) h.2⟩
      simpa [upRen] using
        uses_guard_of b (r + 1) (upRen ren) 0 h.1
  | app f u ihf ihu =>
      simp only [SingleRedex.guard, nonErasing, Bool.and_eq_true] at h ⊢
      exact ⟨⟨trivial, ihf (r := r) (ren := ren) h.1⟩,
        ihu (r := r) (ren := ren) h.2⟩

private theorem guard_uses_app (f u : Term) (r : Nat) (ren : Nat → Nat) :
    uses r (guard r ren (.app f u)) = true := by
  simp [SingleRedex.guard, uses]

private theorem guarded_application_nonErasing (m : Term)
    (h : nonErasing m = true) :
    nonErasing (guard 0 Nat.succ (.app Term.identity m)) = true := by
  exact guard_nonErasing_of _ _ _ (by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by decide, h⟩)

private theorem wrapped_nonErasing (m : Term) (h : nonErasing m = true) :
    nonErasing (single (.app Term.identity m)) = true := by
  have hi : nonErasing Term.identity = true := by
    decide
  simp [single, nonErasing, guard_uses_app,
    guarded_application_nonErasing m h, hi]

private theorem guarded_normal (m : Term) :
    redexes (guard 0 Nat.succ (.app Term.identity m)) = 0 :=
  guard_normal _ _ _

private theorem guard_freeWidth (m : Term) (r : Nat) (ren : Nat → Nat) (n : Nat)
    (scope : freeWidth m ≤ n)
    (bound : ∀ i, i < freeWidth m → ren i < n) :
    freeWidth (SingleRedex.guard r ren m) ≤ max (r + 1) n := by
  induction m generalizing r ren n with
  | var i =>
      simp only [freeWidth] at scope bound ⊢
      have hi : i < n := by omega
      have hr := bound i (by omega)
      simp [SingleRedex.guard, freeWidth]
      omega
  | lam b ih =>
      have bodyScope : freeWidth b ≤ n + 1 := by
        simp only [freeWidth] at scope
        omega
      have bodyBound : ∀ i, i < freeWidth b → upRen ren i < n + 1 := by
        intro i hi
        cases i with
        | zero => simp [upRen]
        | succ j =>
            have hj : j < freeWidth (.lam b) := by
              simp only [freeWidth] at scope hi ⊢
              omega
            have hr := bound j hj
            simp [upRen]
            omega
      have hb := ih (r := r + 1) (ren := upRen ren) (n := n + 1)
        bodyScope bodyBound
      simp only [SingleRedex.guard, freeWidth] at hb ⊢
      omega
  | app f u ihf ihu =>
      have sf : freeWidth f ≤ n := by
        simp only [freeWidth] at scope
        omega
      have su : freeWidth u ≤ n := by
        simp only [freeWidth] at scope
        omega
      have hf := ihf (r := r) (ren := ren) (n := n) sf
        (fun i hi => bound i (by simp only [freeWidth] at scope ⊢; omega))
      have hu := ihu (r := r) (ren := ren) (n := n) su
        (fun i hi => bound i (by simp only [freeWidth] at scope ⊢; omega))
      simp only [SingleRedex.guard, freeWidth] at hf hu ⊢
      omega

private theorem head_normal (m : Term) :
    redexes (.lam (guard 0 Nat.succ (.app Term.identity m))) = 0 := by
  exact guarded_normal m

private theorem wrapped_exactly_one (m : Term) :
    redexes (single (.app Term.identity m)) = 1 :=
  exactly_one _

def identityHead (m : Term) : Term :=
  .lam (guard 0 Nat.succ (.app Term.identity m))

theorem identityHead_scope (m : Term) (h : freeWidth m ≤ 2) :
    freeWidth (identityHead m) ≤ 2 := by
  have hm2 : freeWidth (.app Term.identity m) ≤ 2 := by
    simp only [Term.identity, freeWidth]
    omega
  have hm : freeWidth (.app Term.identity m) ≤ 3 := by omega
  have hb : ∀ i, i < freeWidth (.app Term.identity m) → Nat.succ i < 3 := by
    intro i hi
    have : i < 2 := by omega
    omega
  have hg := guard_freeWidth (.app Term.identity m) 0 Nat.succ 3 hm hb
  simp only [identityHead, freeWidth] at hg ⊢
  omega

def identityTest (m : Term) : Term :=
  .app (identityHead m) Term.identity

theorem identityTest_eq_single (m : Term) :
    identityTest m = single (.app Term.identity m) := rfl

theorem identityHead_normal (m : Term) : redexes (identityHead m) = 0 := by
  exact head_normal m

theorem identityHead_nonErasing (m : Term) (h : nonErasing m = true) :
    nonErasing (identityHead m) = true := by
  have hi : nonErasing Term.identity = true := by decide
  have hm : nonErasing (.app Term.identity m) = true :=
    Bool.and_eq_true_iff.mpr ⟨hi, h⟩
  have hg : nonErasing (guard 0 Nat.succ (.app Term.identity m)) = true :=
    guard_nonErasing_of _ _ _ hm
  simp only [identityHead, nonErasing, Bool.and_eq_true]
  exact ⟨guard_uses_app Term.identity m 0 Nat.succ, hg⟩

theorem identityTest_one_redex (m : Term) : redexes (identityTest m) = 1 := by
  rw [identityTest_eq_single]
  exact wrapped_exactly_one m

theorem identityTest_nonErasing (m : Term) (h : nonErasing m = true) :
    nonErasing (identityTest m) = true := by
  rw [identityTest_eq_single]
  exact wrapped_nonErasing m h

/-! `single_reduces` contracts the guard, and the identity call then contracts
to `m`.  Keeping the second step explicit is what lets subject preservation
recover the exact original result type, rather than only some typability. -/
theorem identityTest_reduces (m : Term) : Steps (identityTest m) m := by
  rw [identityTest_eq_single]
  apply (single_reduces (.app Term.identity m)).trans
  simpa [Term.identity, Subject.inst, Subject.subst, Subject.one]
    using (Steps.cons (.beta (.var 0) m) (Steps.refl m) :
      Steps (.app Term.identity m) m)

private theorem first_wfG : SubjectPreservation.WellFormed D G := by
  intro t ht
  simp [G] at ht
  rcases ht with rfl | rfl | h
  · exact .var rfl
  · exact .var rfl

private theorem source_wfG : ∀ t ∈ G, HasKind D t .star := by
  intro t ht
  simp [G] at ht
  rcases ht with rfl | rfl | h
  · exact .var rfl
  · exact .var rfl

theorem identityTest_first_iff {m : Term} :
    F1.HasType D G (identityTest m) X ↔ F1.HasType D G m X := by
  constructor
  · intro h
    exact SubjectPreservation.typing_steps h first_wfG (identityTest_reduces m)
  · intro h
    rw [identityTest_eq_single]
    apply single_first
    exact .app (first_identity_at D G X (by exact .var rfl)) h

theorem identityTest_source {m : Term} (h : HasType D G m X) :
    HasType D G (identityTest m) X := by
  rw [identityTest_eq_single]
  apply single_source
  exact .app (omega_identity_at D G X (by exact .var rfl)) h

/-! The restricted universal statement uses the same exact source judgment as
Q056.  The syntactic side conditions make the intended non-erasing family
explicit, but the pointwise equivalence itself needs neither condition. -/
def ExactNonErasingAt : Prop :=
  ∀ {m : Term}, freeWidth m ≤ 2 → nonErasing m = true →
    HasType D G m X → F1.HasType D G m X

def ExactIdentityTestAt : Prop :=
  ∀ {m : Term}, freeWidth m ≤ 2 → nonErasing m = true →
    HasType D G m X → F1.HasType D G (identityTest m) X

theorem exactNonErasing_iff_identityTest :
    ExactNonErasingAt ↔ ExactIdentityTestAt := by
  constructor
  · intro all m scope used source
    exact (identityTest_first_iff).2 (all scope used source)
  · intro all m scope used source
    exact (identityTest_first_iff).1 (all scope used source)

/-! This is Q056 with its normality and non-erasure hypotheses written
explicitly. `vs ≠ []` is the `n ≥ 1` condition. The companion predicate
replaces the selected application by the single fixed identity test. -/
def Q056ExactAt : Prop :=
  ∀ {s : Term} {vs : List Term}, vs ≠ [] →
    redexes s = 0 → (∀ v ∈ vs, redexes v = 0) →
    freeWidth s ≤ 2 → (∀ v ∈ vs, freeWidth v ≤ 2) →
    nonErasing (Splice.apps s vs) = true →
    HasType D G (Splice.apps s vs) X →
    F1.HasType D G (Splice.apps s vs) X

def Q056IdentityTestAt : Prop :=
  ∀ {s : Term} {vs : List Term}, vs ≠ [] →
    redexes s = 0 → (∀ v ∈ vs, redexes v = 0) →
    freeWidth s ≤ 2 → (∀ v ∈ vs, freeWidth v ≤ 2) →
    nonErasing (Splice.apps s vs) = true →
    HasType D G (Splice.apps s vs) X →
    redexes (identityHead (Splice.apps s vs)) = 0 ∧
    nonErasing (identityHead (Splice.apps s vs)) = true ∧
    F1.HasType D G (identityTest (Splice.apps s vs)) X

theorem q056ExactAt_iff_identityTest :
    Q056ExactAt ↔ Q056IdentityTestAt := by
  constructor
  · intro all s vs nonempty normalHead normalArgs scopeHead scopeArgs non source
    refine ⟨identityHead_normal _, identityHead_nonErasing _ non, ?_⟩
    exact (identityTest_first_iff).2
      (all nonempty normalHead normalArgs scopeHead scopeArgs non source)
  · intro all s vs nonempty normalHead normalArgs scopeHead scopeArgs non source
    exact (identityTest_first_iff).1
      (all nonempty normalHead normalArgs scopeHead scopeArgs non source).2.2

/-! The genuinely smaller one-operand test.  It quantifies over every normal
non-erasing head `s`, with no hidden arbitrary spine or payload. -/
def IdentityHeadAt : Prop :=
  ∀ {s : Term}, redexes s = 0 → freeWidth s ≤ 2 → nonErasing s = true →
    HasType D G (.app s Term.identity) X →
    F1.HasType D G (.app s Term.identity) X

theorem q056ExactAt_implies_identityHeadAt (h : Q056ExactAt) : IdentityHeadAt := by
  intro s normal scope non source
  have idNormal : redexes Term.identity = 0 := by decide
  have idScope : freeWidth Term.identity ≤ 2 := by decide
  have idNon : nonErasing Term.identity = true := by decide
  have appNon : nonErasing (.app s Term.identity) = true :=
    Bool.and_eq_true_iff.mpr ⟨non, idNon⟩
  exact h (vs := [Term.identity]) (by simp) normal
    (by intro v hv; simp at hv; subst v; exact idNormal)
    scope (by intro v hv; simp at hv; subst v; exact idScope)
    appNon source

theorem exactNonErasing_iff_identityHeadAt :
    ExactNonErasingAt ↔ IdentityHeadAt := by
  constructor
  · intro all s normal scope non source
    have idNon : nonErasing Term.identity = true := by decide
    have appScope : freeWidth (.app s Term.identity) ≤ 2 := by
      simp only [freeWidth, Term.identity]
      omega
    have appNon : nonErasing (.app s Term.identity) = true :=
      Bool.and_eq_true_iff.mpr ⟨non, idNon⟩
    exact all appScope appNon source
  · intro all m scope non source
    have hs : redexes (identityHead m) = 0 := identityHead_normal m
    have hsScope : freeWidth (identityHead m) ≤ 2 := identityHead_scope m scope
    have hsNon : nonErasing (identityHead m) = true :=
      identityHead_nonErasing m non
    have htest : F1.HasType D G (identityTest m) X := by
      exact all hs hsScope hsNon (identityTest_source source)
    exact (identityTest_first_iff).1 htest

theorem q056ExactAt_iff_identityHeadAt :
    Q056ExactAt ↔ IdentityHeadAt := by
  constructor
  · exact q056ExactAt_implies_identityHeadAt
  · intro all s vs nonempty normalHead normalArgs scopeHead scopeArgs non source
    have scope : freeWidth (Splice.apps s vs) ≤ 2 := by
      have raw := SingleRedex.source_scope source
      simpa [Splice.G] using raw
    exact (exactNonErasing_iff_identityHeadAt.mpr all) scope non source

/-! A concrete closed, non-erasing control.  The selected head is
`λz.z x`; after the fixed identity argument it returns `x`.  The discarded
normal term `λk.k x y` mentions both outer variables, so all binders in the
operator are used. -/
private def selected : Term :=
  .lam (.app (.var 0) (.var 2))

private def discarded : Term :=
  .lam (.app (.app (.var 0) (.var 2)) (.var 1))

private def canonical : Term :=
  Splice.operator selected discarded [Term.identity]

private theorem selected_source : HasType D G (Splice.apps selected [Term.identity]) X := by
  have kx : HasKind D X .star := .var rfl
  have kz : HasKind D (.arr X X) .star := .arr kx kx
  have id : HasType D G Term.identity (.arr X X) := omega_identity_at D G X kx
  have body : HasType D ((.arr X X) :: G) (.app (.var 0) (.var 2)) X :=
    .app (.var rfl kz) (.var rfl kx)
  have s : HasType D G selected (.arr (.arr X X) X) :=
    .lam kz body
  simpa [Splice.apps, selected] using (HasType.app s id)

private theorem selected_first : F1.HasType D G (Splice.apps selected [Term.identity]) X := by
  have kx : F1.HasKind D X .star := .var rfl
  have kz : F1.HasKind D (.arr X X) .star := .arr kx kx
  have id : F1.HasType D G Term.identity (.arr X X) := first_identity_at D G X kx
  have body : F1.HasType D ((.arr X X) :: G)
      (.app (.var 0) (.var 2)) X :=
    .app (.var rfl kz) (.var rfl kx)
  have s : F1.HasType D G selected (.arr (.arr X X) X) :=
    .lam kz body
  simpa [Splice.apps, selected] using (F1.HasType.app s id)

private theorem discarded_source : ∃ a, HasType D G discarded a := by
  let a : Ty := .arr (.arr X (.arr Y X)) X
  have kx : HasKind D X .star := .var rfl
  have ky : HasKind D Y .star := .var rfl
  have kdom : HasKind D (.arr X (.arr Y X)) .star := .arr kx (.arr ky kx)
  have kbody : HasType D ((.arr X (.arr Y X)) :: G)
      (.app (.app (.var 0) (.var 2)) (.var 1)) X := by
    exact .app (.app (.var rfl kdom) (.var rfl kx)) (.var rfl ky)
  exact ⟨a, .lam kdom kbody⟩

private theorem discarded_first : ∃ a, F1.HasType D G discarded a := by
  let a : Ty := .arr (.arr X (.arr Y X)) X
  have kx : F1.HasKind D X .star := .var rfl
  have ky : F1.HasKind D Y .star := .var rfl
  have kdom : F1.HasKind D (.arr X (.arr Y X)) .star := .arr kx (.arr ky kx)
  have kbody : F1.HasType D ((.arr X (.arr Y X)) :: G)
      (.app (.app (.var 0) (.var 2)) (.var 1)) X := by
    exact .app (.app (.var rfl kdom) (.var rfl kx)) (.var rfl ky)
  exact ⟨a, .lam kdom kbody⟩

theorem canonical_nonErasing : nonErasing canonical = true := by
  decide

theorem canonical_normal : redexes canonical = 0 := by
  decide

theorem canonical_source : HasType [] [] canonical (.arr ObserverVariable.W ObserverVariable.W) := by
  unfold canonical
  have scope : Splice.Scoped selected discarded [Term.identity] := by
    simp [Splice.Scoped, selected, discarded, freeWidth, Term.identity]
  apply (SpliceOmega.omega_iff scope).2
  exact ⟨selected_source, discarded_source⟩

theorem canonical_first :
    F1.HasType [] [] canonical (.arr ObserverVariable.W ObserverVariable.W) := by
  unfold canonical
  have scope : Splice.Scoped selected discarded [Term.identity] := by
    simp [Splice.Scoped, selected, discarded, freeWidth, Term.identity]
  apply (SpliceFirst.first_iff scope).2
  exact ⟨selected_first, discarded_first⟩

/-! The same discarded term can be paired with an arbitrary source payload.
The only scope premise below is the ordinary two-variable scope required by
the splicing theorem; the exact F₁ equivalence is unconditional once that
syntax is in scope. -/
def identityOperator (m : Term) : Term :=
  Splice.operator (identityHead m) discarded [Term.identity]

theorem identityOperator_source {m : Term}
    (scope : Splice.Scoped (identityHead m) discarded [Term.identity])
    (hm : HasType D G m X) :
    HasType [] [] (identityOperator m) (.arr ObserverVariable.W ObserverVariable.W) := by
  apply (SpliceOmega.omega_iff scope).2
  refine ⟨?_, discarded_source⟩
  simpa [identityOperator, Splice.apps, identityHead, identityTest] using
    (identityTest_source hm)

theorem identityOperator_first_iff {m : Term}
    (scope : Splice.Scoped (identityHead m) discarded [Term.identity]) :
    F1.HasType [] [] (identityOperator m)
        (.arr ObserverVariable.W ObserverVariable.W) ↔
      F1.HasType D G m X := by
  constructor
  · intro h
    have parts := (SpliceFirst.first_iff scope).1 (by simpa [identityOperator] using h)
    exact (identityTest_first_iff).1 (by
      simpa [Splice.apps, identityHead, identityTest] using parts.1)
  · intro hm
    apply (SpliceFirst.first_iff scope).2
    refine ⟨?_, discarded_first⟩
    exact (identityTest_first_iff).2 hm

theorem identityOperator_nonErasing {m : Term} (h : nonErasing m = true) :
    nonErasing (identityOperator m) = true := by
  have hd1 : uses 1 discarded = true := by decide
  have hd0 : uses 0 discarded = true := by decide
  have hd : nonErasing discarded = true := by decide
  have hi : nonErasing Term.identity = true := by decide
  simp [identityOperator, Splice.operator, Splice.apps, nonErasing, uses,
    identityHead_nonErasing m h, hd1, hd0, hd, hi]

theorem identityOperator_normal (m : Term) :
    redexes (identityOperator m) = 0 := by
  have hs : redexes (identityHead m) = 0 := identityHead_normal m
  have hd : redexes discarded = 0 := by decide
  have hi : redexes Term.identity = 0 := by decide
  simp [identityOperator, Splice.operator, Splice.apps, redexes, hs, hd, hi]
  exact ⟨rfl, rfl, rfl⟩

end FrontierResearch.Lowering.RelevantIdentity
