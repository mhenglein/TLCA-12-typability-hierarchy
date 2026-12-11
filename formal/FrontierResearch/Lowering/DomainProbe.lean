import FrontierResearch.Lowering.GuardScheme
import FrontierResearch.Lowering.BinderMaps

/-! A second free-head example. The inner argument calls its input.
This forces an arrow one level deeper in *every* source result. -/
namespace FrontierResearch.Lowering.DomainProbe
open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations
open CallDichotomy NormalInversion LocalKinding DomainHeads

/-- D = λx.(λ_.x) (x I). -/
def probe : Term := .lam (.app (.lam (.var 1)) (.app (.var 0) Term.identity))

/-- N = (λf.f (z (f D))) G. -/
def subject : Term := .app (.lam (calls probe)) guard

private def inspects (a _ : Ty) := Ends a ∨ ∀ s : Nat → Ty, ¬ Ends (a.subst s)

/-- The domain itself has an arrow below its own universal prefix. -/
def nested (a _ : Ty) := Ends a

private theorem inspects_ok : Stable inspects := by
  constructor
  · intro a b h r
    rcases h with left | right
    · exact .inl (left.sub ends_stable r)
    · right
      intro s
      rw [tySS]
      exact right _
  · intro a b x y h cv _
    rcases h with left | right
    · exact .inl (left.conv cv)
    · exact .inr (fun s good => right s (good.conv (Rigid.raw_sub cv.sym s)))

private theorem nested_ok : Stable nested :=
  ⟨fun h s => Form.sub h ends_stable s, fun h cv _ => Form.conv h cv⟩

private theorem inspection (h : HasType d g m t) (eq : m = probe) : Form inspects t := by
  induction h with
  | var | app => cases eq
  | @lam d a g m b ka body _ =>
    cases eq
    obtain ⟨_,_,_,call⟩ := ApplicationResultRead.operands body
    obtain ⟨_,_,op,_⟩ := ApplicationResultRead.operands call
    have use := (SharedLookup.slot_iff ka (g := a :: g) (i := 0) rfl).mp op
    exact .arrow (callable ka use) .refl
  | gen _ ih => exact .all (ih eq) .refl
  | inst _ _ ih => exact (ih eq).inst inspects_ok _
  | conv _ cv _ ih => exact (ih eq).conv cv

private theorem forget (h : Form law t) : Ends t := by
  induction h with
  | arrow _ cv => exact .arrow trivial cv
  | all _ cv ih => exact .all ih cv

private theorem lift_variable (n : Nat) (s : Nat → Ty) (i : Nat) (h : ∃ j, s i = .var j) :
    ∃ j, liftSubN n s (n+i) = .var j := by
  obtain ⟨j,h⟩ := h
  rw [liftSubN_at,h]
  induction n with
  | zero => exact ⟨j,rfl⟩
  | succ n ih =>
    obtain ⟨l,eq⟩ := ih
    exact ⟨l+1,by rw [renameDepth,eq]; rfl⟩

/-- If an arrow appears after each of two substitutions separately, and
at every index at least one substitution leaves a variable, the arrow
was already present. This works for arbitrary higher kinds. -/
theorem disjoint (kt : HasKind d t .star) (r s : Nat → Ty)
    (separate : ∀ i, (∃ j, r i = .var j) ∨ ∃ j, s i = .var j)
    (left : Ends (t.subst r)) (right : Ends (t.subst s)) : Ends t := by
  obtain ⟨qs,b,cv,kb,normal,term,_⟩ := TerminalInputs.from_declaration kt
  rcases LookupHeads.omega_proper_cases normal kb with ⟨q,w,rfl⟩ | ⟨x,y,rfl⟩ | ⟨i,h,sp⟩
  · exact (term q w .refl).elim
  · exact (closePrefix qs (.arrow trivial .refl : Ends (.arr x y))).conv cv.sym
  have impossible (v : Nat → Ty) (good : Ends (t.subst v))
      (slot : ∃ j, liftSubN qs.length v i = .var j) : False := by
    obtain ⟨j,pos⟩ := slot
    have body := good.conv (Rigid.raw_sub cv v)
    rw [IdentityDomain.quantify_subst] at body
    exact no_rigid (sp.sub_variable _ pos) (strip qs body)
  by_cases inner : i < qs.length
  · exact (impossible r left ⟨_,ProducersSyntax.lift_local r inner⟩).elim
  · have pos : qs.length + (i - qs.length) = i := by omega
    rcases separate (i - qs.length) with hr | hs
    · exact (impossible r left (pos ▸ lift_variable qs.length r _ hr)).elim
    · exact (impossible s right (pos ▸ lift_variable qs.length s _ hs)).elim

private theorem domain (ka : HasKind d a .star) (xs : List Ty) (s : Nat → Ty)
    (self : Ends (a.subst (prefixSub xs)))
    (use : inspects (a.subst (liftSubN xs.length s)) b) : Ends a := by
  have both := self.sub ends_stable s
  rw [BinderMaps.subst_prefix] at both
  have outer := Or.resolve_right use (fun deny => deny _ both)
  refine disjoint ka (prefixSub xs) (liftSubN xs.length s) ?_ self outer
  intro i
  by_cases inside : i < xs.length
  · exact .inr ⟨i,ProducersSyntax.lift_local s inside⟩
  · have pos : xs.length + (i - xs.length) = i := by omega
    exact .inl ⟨_,pos ▸ tail_slot xs (i - xs.length)⟩

/-- The typing of x x changes the prefix variables. The proposed
typing of D changes the ambient variables. Neither can hide a rigid
domain from the other. -/
private theorem rule : Transfers inspects nested := by
  intro d a u v ka fn arg
  classical
  by_cases accepts : ∃ s : Nat → Ty, Form inspects (a.subst s)
  · left
    obtain ⟨s,seen⟩ := accepts
    have arrow := (callable ka fn).resolve_right (fun deny => deny s (forget seen))
    have input := arrow.lookup ends_stable rfl arg
    obtain ⟨qs,b,decl,kb,normal,term,read⟩ := TerminalInputs.from_declaration ka
    rcases LookupHeads.omega_proper_cases normal kb with ⟨q,w,rfl⟩ | ⟨x,y,rfl⟩ | ⟨i,h,sp⟩
    · exact (term q w .refl).elim
    · obtain ⟨xs,args,cv⟩ := (read (proper fn) (fun _ _ h => arrow_not_all h)).mp fn
      have self := input.conv (RigidAtoms.conv_arr_parts cv).1.sym
      have other := seen.conv (Rigid.raw_sub decl s)
      rw [IdentityDomain.quantify_subst,← args.length_eq] at other
      have use := (strip qs other).ends inspects_ok
      cases kb with
      | arr kx _ =>
        have dom := domain kx xs s self use
        exact (closePrefix qs (.arrow dom .refl : Form nested (.arr x y))).conv decl.sym
    · have rigid := sp.sub_variable Ty.var (j := i) rfl
      rw [tyIdentity] at rigid
      exact (no_rigid rigid (strip qs (arrow.conv decl))).elim
  · exact .inr (fun s h => accepts ⟨s,h⟩)

theorem result (h : HasType d g subject t) (wf : ∀ a ∈ g, HasKind d a .star) :
    Form nested t :=
  transfer nested_ok rule (probe := probe) (fun arg => inspection arg rfl) h rfl wf

/-- Every concrete argument type must itself contain an arrow after
its leading quantifiers. In particular a fresh type variable fails. -/
theorem input (h : HasType d g subject (.arr a b)) (wf : ∀ x ∈ g, HasKind d x .star) :
    Ends a := (result h wf).ends nested_ok

theorem no_scheme (wf : ∀ a ∈ g, HasKind d a .star) :
    ¬ HasType d g subject UniformArrowOperand.scheme := by
  intro h
  have form := result h wf
  have body : Form nested (.arr (.var 1) (.var 0)) := strip [.star,.star] form
  exact no_rigid .var (body.ends nested_ok)

open FreeHeadLowering ParallelHead Subject

private abbrev twice (x : Ty) := Ty.arr (.arr x x) (.arr x x)

/-- P = ∀X.K(X)→K(X), with K(X) = (X→X)→(X→X). -/
def P := Ty.all .star (.arr (twice (.var 0)) (twice (.var 0)))

private theorem kp : F1.HasKind d P .star := by
  have k : F1.HasKind (.star :: d) (.var 0) .star := .var rfl
  have a := F1.HasKind.arr k k
  exact .all (.arr (.arr a a) (.arr a a))

private theorem probe_typed : F1.HasType [] g probe P := by
  have k : F1.HasKind [.star] (.var 0) .star := .var rfl
  have a := F1.HasKind.arr k k
  have b := F1.HasKind.arr a a
  exact .gen (.lam b (.app (.lam a (.var rfl b))
    (.app (.var rfl b) (.lam k (.var rfl k)))))

/-- Applying x to itself uses the instances X = (T→T) and X = T.
Choose the closed T = bottom here. -/
private theorem guard_typed : F1.HasType [] g guard (.arr P P) := by
  have x : F1.HasType [] (P :: g) (.var 0) P := .var rfl kp
  have k : F1.HasKind [] bottom .star := .all (.var rfl)
  have op := F1.HasType.inst x (.arr k k)
  have arg := F1.HasType.inst x k
  have xx := F1.HasType.app op arg
  exact .lam kp (.app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl kp)) xx)

theorem positive : F1.HasType [] [bottom] subject P := by
  have f : F1.HasType [] [.arr P P,bottom] (.var 0) (.arr P P) := .var rfl (.arr kp kp)
  have z : F1.HasType [] [.arr P P,bottom] (.var 1) bottom := .var rfl (.all (.var rfl))
  exact .app (.lam (.arr kp kp) (.app f
    (.app (.inst z (.arr kp kp)) (.app f probe_typed)))) guard_typed

theorem typable : F1.Typable subject :=
  ⟨[],[bottom],P,trivial,by simpa using
    (show F1.HasKind [] bottom .star from .all (.var rfl)),positive⟩

/-- During the outer contraction G can already reduce to I.
The next round can contract the two newly created identity calls. -/
theorem two_rounds : ∃ v, Round subject v ∧ Round v (.app (.var 0) probe) := by
  have step : Round guard Term.identity :=
    .lam (.beta .var (.refl (.app (.var 0) (.var 0))))
  refine ⟨inst (calls probe) Term.identity,.beta (.refl _) step,?_⟩
  change Round (.app Term.identity (.app (.var 0) (.app Term.identity probe))) _
  exact .beta .var (.app .var (.beta .var (.refl _)))

theorem free : BottomObstruction.ReachesFree subject := by
  obtain ⟨_,one,two⟩ := two_rounds
  exact ⟨_,one.steps.trans two.steps,rfl⟩

theorem no_first : ¬ F1.HasType [] (CriticalDemands.context n) subject UniformArrowOperand.scheme := by
  intro h
  apply no_scheme _ (F1.Embedding.hasType_embed h)
  intro t mem
  exact (List.mem_replicate.mp mem).2 ▸ HasKind.all (HasKind.var rfl)

theorem no_bottom : ¬ FreeOperand.AtBottom subject := by
  rintro ⟨n,h⟩
  exact no_first (n := n) (.inst h (.all (.all (.arr (.var rfl) (.var rfl)))))

end FrontierResearch.Lowering.DomainProbe
