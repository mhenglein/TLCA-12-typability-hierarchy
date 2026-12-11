import FrontierResearch.Lowering.ReplacementConsumer
import FrontierResearch.Lowering.SingleUseReduction
import FrontierResearch.Lowering.PolymorphicExpansion

/-! A higher-order call may be made on a computed expression. If contracting
single-use redexes exposes a marked variable, recover the original expression
at that variable's replacement declaration before replaying the type choices. -/
namespace FrontierResearch.Lowering.ComputedReplacement
open Problem5 Problem5.Omega OmegaTrace ExactLookup ReplacementConsumer
open LinearExpansion FixedOperator

private theorem count_step (h : LinearStep m n) (i : Nat) :
    occurrences i n = occurrences i m := by
  induction h generalizing i with
  | beta b u once => simp only [RelevantSupport.occurrences_inst,occurrences,once,Nat.mul_one]
  | lam _ ih => exact ih (i+1)
  | left _ ih | right _ ih => simp only [occurrences,ih]

private theorem count_steps (path : LinearSteps m n) (i : Nat) :
    occurrences i n = occurrences i m := by
  induction path with
  | refl => rfl
  | cons step _ ih => exact ih.trans (count_step step i)

/-- A renaming that fixes every free variable of the expression fixes the expression. -/
private theorem rename_used (m : Term) (r : Nat → Nat)
    (agree : ∀ i, 0 < occurrences i m → r i = i) : Subject.rename r m = m := by
  induction m generalizing r with
  | var i => exact congrArg Term.var (agree i (by simp [occurrences]))
  | app f u ihf ihu =>
    simp only [Subject.rename]
    congr 1
    · apply ihf
      intro i h
      apply agree
      simp only [occurrences]
      omega
    · apply ihu
      intro i h
      apply agree
      simp only [occurrences]
      omega
  | lam b ih =>
    apply congrArg Term.lam
    apply ih
    intro i h
    cases i with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (agree j h)

private theorem at_declaration (path : LinearSteps m (.var i))
    (kp : F1.HasKind [] p .star) (slot : e[i]? = some p) :
    F1.HasType d e m p := by
  let dummy := List.replicate (i+1) p
  have atP : F1.HasKind d p .star := Shared.closed_kind kp
  have base : F1.HasType d dummy (.var i) p := .var (by simp [dummy]) atP
  have wf : SubjectPreservation.WellFormed d dummy := by
    intro x mem
    have eq : x = p := (List.mem_replicate.mp mem).2
    exact eq ▸ atP
  have original := PolymorphicExpansion.reverse_steps path base wf
  have changed := SubjectPreservation.typing_rename original (fun _ => i) (g' := e) (by
    intro j x look
    have mem := List.mem_of_getElem? look
    have eq : x = p := (List.mem_replicate.mp mem).2
    exact eq ▸ slot)
  rw [rename_used] at changed
  · exact changed
  · intro j positive
    rw [← count_steps path j] at positive
    by_cases equal : i = j
    · exact equal
    · simp [occurrences,Ne.symm equal] at positive

/-- A general reduction path suffices when the unreduced term can carry P.
This certificate is needed only at the shared declaration, independently of
the possibly higher-order result requested by the source. -/
theorem replay_at_declaration (path : Subject.Steps m (.var i)) (wf : ∀ x ∈ g, HasKind d x .star)
    (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a)
    (old : g[i]? = some a) (atP : Ordinary d e m p) (use : HasType d g m t) :
    Ordinary d e m t := by
  have reduced := SpliceOmega.typing_steps use wf path
  have request := (SharedLookup.slot_iff (ProducersSyntax.omega_closed (LocalKinding.proper back)) old).mp reduced
  have answer := OpenObservations.replace_from_closed (F1.Embedding.hasKind_embed kp) back request
  exact ExactLookup.replay (LookupNormalForm.of_hasType answer rfl rfl) atP (Shared.closed_kind kp) .refl

/-- Keep the computed subject and its exact Fω result. Only the redexes
contracted on the path need single-use binders. The surrounding context may
contain higher-order declarations. -/
theorem computed_lookup (path : LinearSteps m (.var i)) (wf : ∀ x ∈ g, HasKind d x .star)
    (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a)
    (old : g[i]? = some a) (fresh : e[i]? = some p) (use : HasType d g m t) :
    Ordinary d e m t :=
  replay_at_declaration (subject_steps_of_linear path) wf kp back old
    (LocalReduction.embed (at_declaration path kp fresh)) use

/-- Check the term's single-use normal form only to locate its declaration. -/
def site (marks : Nat → Bool) (m : Term) : Bool :=
  match SingleUseReduction.normalForm m with
  | .var i => marks i
  | _ => false

private def sites : Sites where
  site := site
  Scope := fun d g => ∀ x ∈ g, HasKind d x .star
  lam wf ka := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ka
    · exact wf _ old
  gen wf := by
    intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact ProducersSyntax.omega_rename (wf _ hy) (fun {_ _} h => h)
  resolve := by
    intro d g e marks m t wf lay hit use
    unfold site at hit
    cases eq : SingleUseReduction.normalForm m with
    | var i =>
      rw [eq] at hit
      obtain ⟨a,p,old,fresh,kp,back⟩ := lay.marked i hit
      exact computed_lookup (eq ▸ SingleUseReduction.path m) wf kp back old fresh use
    | lam | app => simp [eq] at hit

def check (marks : Nat → Bool) (trace : Trace d g m t) : Bool :=
  ReplacementConsumer.scan site marks trace

theorem replay (trace : Trace d g m t) (ok : check marks trace = true)
    (wf : ∀ x ∈ g, HasKind d x .star) (lay : Layout marks g e) : Ordinary d e m t :=
  replay_sites sites trace ok wf lay

theorem whole (supplier : F1.HasType [] [] u p) (back : HasType [] [p] (.var 0) a)
    (client : Trace d (a :: g) body t) (ok : check headOnly client = true)
    (wf : ∀ x ∈ g, HasKind d x .star) : Ordinary d g (.app (.lam body) u) t := by
  apply reassemble supplier
  apply replay client ok _ (head_layout (F1.Boundary.typing_is_proper supplier) back)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ProducersSyntax.omega_closed (LocalKinding.proper back)
  · exact wf _ mem

end FrontierResearch.Lowering.ComputedReplacement
