import FrontierResearch.Lowering.TraceLowering

/-! Decide the source criterion for a given raw proof tree and finite
observation tables. Every constructor asked to normalize has a source kind
proof from the tree or the well-formed term context. -/
namespace FrontierResearch.Lowering.TraceCheck

open Problem5 Problem5.Omega ProducersSyntax SourceForms OmegaTrace
open TraceLowering

def headIndex : Ty → Option Nat
  | .var i => some i
  | .app f _ => headIndex f
  | _ => none

theorem head_observation (o : Observation k) (f : Ty) : headIndex (o.apply f) = headIndex f := by
  induction o generalizing f with
  | done => rfl
  | arg a _ _ ih => exact ih (.app f a)

def matchesHead (p : Policy) (d : List Kind) (t : Ty) : Bool :=
  match headIndex t with
  | none => false
  | some n =>
    match d[n]? with
    | none => false
    | some k => decide (∃ i, (p.obs k i).apply (.var n) = t)

def isShape (p : Policy) (d : List Kind) : Ty → Bool
  | .arr a b => isShape p d a && isShape p d b
  | .all k b => isShape p (k :: d) b
  | t => matchesHead p d t

private theorem head_shape (h : matchesHead p d t = true) : Shape p d t := by
  unfold matchesHead at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i n _ k hk
      obtain ⟨i, eq⟩ := of_decide_eq_true h
      exact eq ▸ Shape.var (i := i) hk

private theorem matches_head {n : Nat} (h : d[n]? = some k) (i : Fin (p.count k)) :
    isShape p d ((p.obs k i).apply (.var n)) = true := by
  let t := (p.obs k i).apply (.var n)
  have head : headIndex t = some n := head_observation _ _
  have ok : matchesHead p d t = true := by
    simp only [matchesHead, head, h, decide_eq_true_eq]
    exact ⟨i, rfl⟩
  change isShape p d t = true
  generalize t = u at head ok ⊢
  cases u <;> first | exact ok | contradiction

theorem matches_iff (p : Policy) (d : List Kind) (t : Ty) : isShape p d t = true ↔ Shape p d t := by
  constructor
  · induction t generalizing d with
    | arr _ _ a b => intro h; exact .arr (a d (Bool.and_eq_true_iff.mp h).1) (b d (Bool.and_eq_true_iff.mp h).2)
    | all k _ ih => intro h; exact .all (ih (k :: d) h)
    | var | abs | app => exact head_shape
  · intro h
    induction h with
    | var look => exact matches_head look _
    | arr _ _ l r => exact Bool.and_eq_true_iff.mpr ⟨l,r⟩
    | all _ ih => exact ih

theorem shape_normal (h : Shape p d t) : ConversionNormal.BetaNormal t := by
  induction h with
  | @var d n k i _ => exact p.normal k i n
  | arr _ _ l r => exact .arr l r
  | all _ ih => exact .all ih

def fitsCheck (p : Policy) (h : HasKind d t .star) : Bool := isShape p d (ConversionKeys.key h).val

theorem fitsCheck_iff (p : Policy) (h : HasKind d t .star) : fitsCheck p h = true ↔ Fits p d t := by
  change isShape p d (ConversionKeys.key h).val = true ↔ _
  rw [matches_iff]
  constructor
  · intro hs; exact ⟨_, hs, (ConversionKeys.key h).property.2⟩
  · rintro ⟨u, hu, eq⟩
    obtain ⟨v, l, r⟩ := ConversionCore.convJoin ((ConversionKeys.key h).property.2.sym.trans eq)
    have same := (ConversionNormal.normalStarEq (ConversionKeys.key h).property.1 l).symm.trans
      (ConversionNormal.normalStarEq (shape_normal hu) r)
    exact same ▸ hu

def traceCheck (p : Policy) : {d : List Kind} → {g : List Ty} → {m : Term} → {a : Ty} →
    Trace d g m a → Bool
  | _, _, _, _, .var _ _ => true
  | _, _, _, _, .lam ha body => fitsCheck p ha && traceCheck p body
  | _, _, _, _, .app f u => traceCheck p f && traceCheck p u
  | _, _, _, _, .gen body => traceCheck p body
  | _, _, _, _, @Trace.inst _ _ _ k _ _ body hu =>
      traceCheck p body && decide (∀ i, fitsCheck p ((p.obs k i).kinding hu) = true)
  | _, _, _, _, .conv body _ _ => traceCheck p body

theorem traceCheck_iff (p : Policy) (t : Trace d g m a) : traceCheck p t = true ↔ Admissible p t := by
  induction t with
  | var => simp [traceCheck, Admissible]
  | lam _ _ ih => simp only [traceCheck, Admissible, Bool.and_eq_true_iff, fitsCheck_iff, ih]
  | app _ _ f u => simp only [traceCheck, Admissible, Bool.and_eq_true_iff, f, u]
  | gen _ ih => exact ih
  | inst _ _ ih => simp only [traceCheck, Admissible, Bool.and_eq_true_iff, decide_eq_true_eq, fitsCheck_iff, ih]
  | conv _ _ _ ih => exact ih

def checkContext (p : Policy) (g : List Ty) (hg : ∀ x ∈ g, HasKind d x .star) : Bool :=
  g.attach.all fun x => fitsCheck p (hg x.val x.property)

theorem checkContext_iff (p : Policy) (hg : ∀ x ∈ g, HasKind d x .star) :
    checkContext p g hg = true ↔ ∀ x ∈ g, Fits p d x := by
  simp only [checkContext, List.all_eq_true, List.mem_attach, forall_const, fitsCheck_iff, Subtype.forall]

theorem checked_same_term (p : Policy) (t : Trace d g m a) (hg : ∀ x ∈ g, HasKind d x .star)
    (ok : traceCheck p t && checkContext p g hg) : F1.Typable m := by
  have pair := Bool.and_eq_true_iff.mp ok
  exact same_term p t ((traceCheck_iff p t).mp pair.1) ((checkContext_iff p hg).mp pair.2)

end FrontierResearch.Lowering.TraceCheck
