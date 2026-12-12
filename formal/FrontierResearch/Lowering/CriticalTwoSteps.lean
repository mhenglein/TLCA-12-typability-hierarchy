import FrontierResearch.Lowering.CriticalSpine
import FrontierResearch.Lowering.ProbeSingleDevelop

/-! A critical root application can be made to normalize to the identity
in just two contractions. Typing still has to account for the discarded body. -/
namespace FrontierResearch.Lowering.CriticalTwoSteps

open Problem5 Problem5.Omega Subject CriticalHead SingleRedex
open SubjectPreservation FixedResultReduction

/-- (λ_.I) b, where the identity I is closed. -/
def discard (b : Term) : Term := .app (.lam Term.identity) b

/-- (λx.(λ_.I) b) u. The entire old body b stays in the scope of x. -/
def test (b u : Term) : Term := .app (.lam (discard b)) u

private theorem first_id : F1.HasType d g Term.identity Rigid.unitTy :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem source_id : HasType d g Term.identity Rigid.unitTy :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem first_drop (h : F1.HasType d g b t) :
    F1.HasType d g (discard b) Rigid.unitTy :=
  .app (.lam (F1.Boundary.typing_is_proper h) first_id) h

/-- Any F₁ typing of the test forces a typing of the original call.
Conversely the test can return the fixed type ∀X.X → X. -/
theorem first_iff : F1.Typable (test b u) ↔ F1.Typable (.app (.lam b) u) := by
  constructor
  · rintro ⟨d,g,t,first,wf,h⟩
    obtain ⟨_,_,op,arg⟩ := SpliceFirst.app_parts h rfl
    obtain ⟨p,_,body,dom,_⟩ := F1Abstraction.arrow_view op
    obtain ⟨r,_,_,hb⟩ := SpliceFirst.app_parts body rfl
    have kp := (F1.conv_wellKinded dom).2
    exact ⟨d,g,r,first,wf,.app (.lam kp hb) (.conv arg dom kp)⟩
  · rintro ⟨d,g,t,first,wf,h⟩
    obtain ⟨_,_,op,arg⟩ := SpliceFirst.app_parts h rfl
    obtain ⟨p,_,body,dom,_⟩ := F1Abstraction.arrow_view op
    have kp := (F1.conv_wellKinded dom).2
    exact ⟨d,g,Rigid.unitTy,first,wf,.app (.lam kp (first_drop body)) (.conv arg dom kp)⟩

/-- The source result type of the test can be fixed in advance. -/
theorem source_unit (h : Omega.Typable (.app (.lam b) u)) :
    ∃ d g, (∀ t ∈ g, HasKind d t .star) ∧ HasType d g (test b u) Rigid.unitTy := by
  obtain ⟨d,g,t,wf,ht⟩ := h
  obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands ht
  have k := LocalKinding.proper op
  have hb := IdentityLookup.body_at_arrow op wf (LocalTrace.left k) (LocalTrace.right k)
  exact ⟨d,g,wf,.app (.lam (LocalTrace.left k)
    (.app (.lam (LocalKinding.proper hb) source_id) hb)) arg⟩

theorem source_iff : Omega.Typable (test b u) ↔ Omega.Typable (.app (.lam b) u) := by
  constructor
  · rintro ⟨d,g,t,wf,h⟩
    obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands (f := .lam (discard b)) h
    have k := LocalKinding.proper op
    have body := IdentityLookup.body_at_arrow op wf (LocalTrace.left k) (LocalTrace.right k)
    obtain ⟨r,_,_,hb⟩ := ApplicationResultRead.operands (f := .lam Term.identity) body
    exact ⟨d,g,r,wf,.app (.lam (LocalTrace.left k) hb) arg⟩
  · intro h
    obtain ⟨d,g,wf,ht⟩ := source_unit h
    exact ⟨d,g,_,wf,ht⟩

/-- The two orders of contraction both reach I, even when b or u has
further reductions. Longer paths may also exist. -/
theorem paths (b u : Term) :
    Step (test b u) (discard (inst b u)) ∧ Step (discard (inst b u)) Term.identity ∧
    Step (test b u) (.app (.lam Term.identity) u) ∧
      Step (.app (.lam Term.identity) u) Term.identity :=
  ⟨.beta (discard b) u, .beta Term.identity _, .left (.lam (.beta Term.identity b)),
    .beta Term.identity u⟩

private theorem typable_drop (h : F1.Typable b) : F1.Typable (discard b) := by
  obtain ⟨d,g,t,first,wf,ht⟩ := h
  exact ⟨d,g,_,first,wf,first_drop ht⟩

private theorem no_id (s : Step Term.identity m) : False := by
  cases s with
  | lam s => cases s

private theorem preserve (c : Critical (.app (.lam b) u)) : Critical (test b u) := by
  refine ⟨source_iff.mpr c.source,fun low => c.fails (first_iff.mp low),?_⟩
  intro z e
  have arg := c.smaller _ .argument
  have body := body_typable (c.smaller _ .function)
  unfold test discard at e
  cases e with
  | argument => exact arg
  | function => exact lambda_of_body (typable_drop body)
  | step s =>
    cases s with
    | beta => exact typable_drop (c.smaller _ (.step (.beta b u)))
    | right s => exact first_iff.mpr (c.smaller _ (.step (.right s)))
    | left s =>
      cases s with
      | lam s =>
        cases s with
        | beta => exact typable_drop arg
        | right s => exact first_iff.mpr (c.smaller _ (.step (.left (.lam s))))
        | left s =>
          cases s with
          | lam s => exact (no_id s).elim

private theorem reflect (c : Critical (test b u)) : Critical (.app (.lam b) u) := by
  refine ⟨source_iff.mp c.source,fun low => c.fails (first_iff.mpr low),?_⟩
  intro z e
  cases e with
  | argument => exact c.smaller _ .argument
  | function =>
    exact lambda_of_body (argument_typable (body_typable (c.smaller _ .function)))
  | step s =>
    cases s with
    | beta => exact argument_typable (c.smaller _ (.step (paths b u).1))
    | right s => exact first_iff.mp (c.smaller _ (.step (.right s)))
    | left s =>
      cases s with
      | lam s => exact first_iff.mp (c.smaller _ (.step (.left (.lam (.right s)))))

/-- The wrapper preserves and reflects all parts of criticality, including
the steps in the body and argument that the two-step path skips. -/
theorem critical_iff : Critical (test b u) ↔ Critical (.app (.lam b) u) :=
  ⟨reflect,preserve⟩

/-- A failure has a critical witness with source type ∀X.X → X whose
shortest path to a full normal form has length exactly two. -/
theorem fixed_witness (failure : ∃ m, Omega.Typable m ∧ ¬ F1.Typable m) :
    ∃ b u, Critical (test b u) ∧
      (∃ d g, (∀ t ∈ g, HasKind d t .star) ∧ HasType d g (test b u) Rigid.unitTy) ∧
      0 < redexes (test b u) ∧ (∀ z, Step (test b u) z → 0 < redexes z) ∧
      Step (test b u) (discard (inst b u)) ∧
      Step (discard (inst b u)) Term.identity ∧ redexes Term.identity = 0 := by
  obtain ⟨b,u,c⟩ := CriticalSpine.root failure
  have wrapped := critical_iff.mpr c
  refine ⟨b,u,wrapped,source_unit c.source,?_,fun _ s => ProbeSingleDevelop.critical wrapped s,
    (paths b u).1,(paths b u).2.1,rfl⟩
  change 0 < 1 + redexes (discard b) + redexes u
  omega

/-- Q178 in its original form, with unrestricted contextual steps. -/
theorem two_iff :
    (∃ m n w, Critical m ∧ Step m n ∧ Step n w ∧ redexes w = 0) ↔
    (∃ m, Omega.Typable m ∧ ¬ F1.Typable m) := by
  constructor
  · rintro ⟨m,_,_,c,_⟩
    exact ⟨m,c.source,c.fails⟩
  · intro failure
    obtain ⟨b,u,c,_,_,_,s,t,nf⟩ := fixed_witness failure
    exact ⟨_,_,_,c,s,t,nf⟩

/-- To prove collapse it suffices to type terms that reach I in two
steps and have an Fω typing at the fixed closed result type ∀X.X → X. -/
theorem collapse_iff :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ d g m n, (∀ t ∈ g, HasKind d t .star) → HasType d g m Rigid.unitTy →
      Step m n → Step n Term.identity → F1.Typable m := by
  constructor
  · exact fun all d g m _ wf ht _ _ => all m ⟨d,g,_,wf,ht⟩
  · intro solve m high
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,u,c,⟨d,g,wf,ht⟩,_,_,s,t,_⟩ := fixed_witness ⟨m,high,bad⟩
    exact c.fails (solve d g _ _ wf ht s t)

end FrontierResearch.Lowering.CriticalTwoSteps
