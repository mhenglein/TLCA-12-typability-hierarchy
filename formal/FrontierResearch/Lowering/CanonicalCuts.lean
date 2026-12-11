import FrontierResearch.Lowering.ProperCut

/-! A syntax-directed, scope-aware extraction of maximal proper children.

The extractor works on the actual Fω type syntax.  A cut is made only when
`ProperCut.eligible` says that the current subtree has kind `star` and uses
none of the surrounding local binders.  The child stored at a cut is the
canonical term obtained by closing those binders with `ScopeProbe.strip`.
Thus the operation has a stable ambient-context child list even when the cut
occurs below several `all` or `abs` nodes.
-/
namespace FrontierResearch.Lowering.CanonicalCuts

open Problem5 Problem5.Omega
open FiniteClients
open ProperCut
open ConversionCore

private def under (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => p i

/-! Operations consume a list of children in preorder.  The operation is
actual decidable syntax, not a function field, so it can be named, compared,
and connected to a finite signature.  `run` is total on malformed lists and
uses `.var 0` for an absent child.  `Plan.complete` below ensures that
extracted plans never take this fallback path. -/
inductive Operation where
  | hole
  | bound (i : Nat)
  | outer (i : Nat)
  | arr (left right : Operation)
  | app (left right : Operation)
  | all (k : Kind) (body : Operation)
  | abs (k : Kind) (body : Operation)
  deriving DecidableEq, Repr

namespace Operation

def arity : Operation → Nat
  | .hole => 1
  | .bound _ | .outer _ => 0
  | .arr a b | .app a b => arity a + arity b
  | .all _ a | .abs _ a => arity a

def run : Operation → Nat → List Ty → Ty
  | .hole, depth, xs =>
      match xs with
      | [] => .var 0
      | t :: _ => renameDepth depth t
  | .bound i, _, _ => .var i
  | .outer i, depth, _ => .var (depth + i)
  | .arr a b, depth, xs =>
      .arr (run a depth (xs.take (arity a)))
        (run b depth (xs.drop (arity a)))
  | .app a b, depth, xs =>
      .app (run a depth (xs.take (arity a)))
        (run b depth (xs.drop (arity a)))
  | .all k a, depth, xs => .all k (run a (depth + 1) xs)
  | .abs k a, depth, xs => .abs k (run a (depth + 1) xs)

end Operation

structure Plan where
  operation : Operation
  children : List Ty
  complete : children.length = Operation.arity operation

namespace Plan

def run (p : Plan) (depth : Nat) : Ty := Operation.run p.operation depth p.children

def cut (t : Ty) : Plan :=
  { operation := Operation.hole
    children := [t]
    complete := rfl }

def bound (i : Nat) : Plan :=
  { operation := Operation.bound i
    children := []
    complete := rfl }

def outer (i : Nat) : Plan :=
  { operation := Operation.outer i
    children := []
    complete := rfl }

def arr (a b : Plan) : Plan :=
  { operation := Operation.arr a.operation b.operation
    children := a.children ++ b.children
    complete := by simp [Operation.arity, a.complete, b.complete] }

def app (a b : Plan) : Plan :=
  { operation := Operation.app a.operation b.operation
    children := a.children ++ b.children
    complete := by simp [Operation.arity, a.complete, b.complete] }

def all (k : Kind) (a : Plan) : Plan :=
  { operation := Operation.all k a.operation
    children := a.children
    complete := by simp [Operation.arity, a.complete] }

def abs (k : Kind) (a : Plan) : Plan :=
  { operation := Operation.abs k a.operation
    children := a.children
    complete := by simp [Operation.arity, a.complete] }

private theorem take_children (a b : Plan) :
    (a.children ++ b.children).take (Operation.arity a.operation) = a.children := by
  rw [List.take_append]
  rw [← a.complete]
  simp

private theorem drop_children (a b : Plan) :
    (a.children ++ b.children).drop (Operation.arity a.operation) = b.children := by
  rw [List.drop_append]
  rw [← a.complete]
  simp

theorem run_arr (a b : Plan) (depth : Nat) :
    Plan.run (Plan.arr a b) depth = .arr (Plan.run a depth) (Plan.run b depth) := by
  simp only [Plan.run, Plan.arr, Operation.run, Operation.arity]
  rw [take_children, drop_children]

theorem run_app (a b : Plan) (depth : Nat) :
    Plan.run (Plan.app a b) depth = .app (Plan.run a depth) (Plan.run b depth) := by
  simp only [Plan.run, Plan.app, Operation.run, Operation.arity]
  rw [take_children, drop_children]

theorem run_all (k : Kind) (a : Plan) (depth : Nat) :
    Plan.run (Plan.all k a) depth = .all k (Plan.run a (depth + 1)) := by
  rfl

theorem run_abs (k : Kind) (a : Plan) (depth : Nat) :
    Plan.run (Plan.abs k a) depth = .abs k (Plan.run a (depth + 1)) := by
  rfl

end Plan

/-! Closing a movable child is canonical, rather than an arbitrary witness
from `movable_iff`.  The direct round-trip lemma below also shows that this
choice is extensionally the witness supplied by `ProperCut.extract`. -/
def canonical (locals : List Kind) (t : Ty) : Ty :=
  t.subst (ScopeProbe.strip locals)

private theorem strip_tail (locals : List Kind) (i : Nat) :
    ScopeProbe.strip locals (locals.length + i) = .var i := by
  induction locals with
  | nil => simp [ScopeProbe.strip]
  | cons k locals ih =>
      simpa [Nat.succ_add, ScopeProbe.strip] using ih

private theorem renameDepth_eq_rename (n : Nat) (t : Ty) :
    renameDepth n t = t.rename (n + ·) := by
  induction n generalizing t with
  | zero =>
      have e : (fun x => 0 + x) = id := by
        funext x
        simp
      simpa only [renameDepth, e] using (ConversionNormal.renameId t).symm
  | succ n ih =>
      simp only [renameDepth, ih]
      rw [ConversionCore.tyRR]
      congr 1
      funext i
      cases i <;> simp [Nat.succ_add]

private theorem subst_agree (t : Ty) (p : Nat → Bool) (h : allFree p t = true)
    {s u : Nat → Ty} (eq : ∀ i, p i = true → s i = u i) :
    t.subst s = t.subst u := by
  induction t generalizing p s u with
  | var i => exact eq i h
  | arr _ _ l r | app _ _ l r =>
      have both := Bool.and_eq_true_iff.mp h
      simp only [Ty.subst, l p both.1 eq, r p both.2 eq]
  | all _ _ ih | abs _ _ ih =>
      simp only [Ty.subst]
      congr 1
      apply ih (under p) h
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact congrArg (Ty.rename Nat.succ) (eq i hi)

private theorem canonical_roundtrip
    (kt : HasKind (locals ++ ctx) t k)
    (movable_ok : ProperCut.movable locals.length t = true) :
    renameDepth locals.length (canonical locals t) = t := by
  unfold canonical
  rw [renameDepth_eq_rename, ConversionCore.tyRS]
  apply Eq.trans _ (ConversionCore.tyIdentity t)
  apply subst_agree t _ movable_ok
  intro i hi
  have le : locals.length ≤ i := of_decide_eq_true hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [strip_tail]
  rfl

private theorem canonical_kind (kt : HasKind (locals ++ ctx) t k) :
    HasKind ctx (canonical locals t) k :=
  LocalKinding.kind_subst kt (ScopeProbe.strip_valid locals)

/-! The extractor is total and deterministic.  The Boolean flag is false only
at the root; every proper child is visited with true, so an eligible node is
cut as a whole and its descendants are not visited. -/
def extractAt : Bool → (locals ambient : List Kind) → Ty → Plan
  | cut, locals, ambient, .var i =>
      if cut = true ∧ eligible locals ambient (.var i) = true then
        Plan.cut (canonical locals (.var i))
      else if h : i < locals.length then
        Plan.bound i
      else
        Plan.outer (i - locals.length)
  | cut, locals, ambient, .arr a b =>
      if cut = true ∧ eligible locals ambient (.arr a b) = true then
        Plan.cut (canonical locals (.arr a b))
      else
        Plan.arr (extractAt true locals ambient a) (extractAt true locals ambient b)
  | cut, locals, ambient, .all k b =>
      if cut = true ∧ eligible locals ambient (.all k b) = true then
        Plan.cut (canonical locals (.all k b))
      else
        Plan.all k (extractAt true (k :: locals) ambient b)
  | cut, locals, ambient, .abs k b =>
      if cut = true ∧ eligible locals ambient (.abs k b) = true then
        Plan.cut (canonical locals (.abs k b))
      else
        Plan.abs k (extractAt true (k :: locals) ambient b)
  | cut, locals, ambient, .app f a =>
      if cut = true ∧ eligible locals ambient (.app f a) = true then
        Plan.cut (canonical locals (.app f a))
      else
        Plan.app (extractAt true locals ambient f) (extractAt true locals ambient a)

def extract (locals ambient : List Kind) (t : Ty) : Plan :=
  extractAt false locals ambient t

private theorem eligible_star
    (kt : HasKind (locals ++ ctx) t k)
    (h : eligible locals ctx t = true) :
    HasKind (locals ++ ctx) t .star := by
  simp only [eligible, Bool.and_eq_true, beq_iff_eq] at h
  have infer_ok : ProducersReadback.infer (locals ++ ctx) t = some .star := h.1
  exact ProducersReadback.infer_iff.mp infer_ok

private theorem extractAt_run
    (cut : Bool) (kt : HasKind (locals ++ ctx) t k) :
    Plan.run (extractAt cut locals ctx t) locals.length = t := by
  induction t generalizing locals k cut with
  | var i =>
      by_cases hc : cut = true ∧ eligible locals ctx (.var i) = true
      · simp only [extractAt, hc, ↓reduceIte]
        have ks : HasKind (locals ++ ctx) (.var i) .star := eligible_star kt hc.2
        have parts :
            ProducersReadback.infer (locals ++ ctx) (.var i) = some .star ∧
              movable locals.length (.var i) = true := by
          simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
        have hm := parts.2
        have _independent := (ProperCut.movable_iff ks).mp hm
        simpa [extractAt, hc, Plan.run, Plan.cut, Operation.run] using
          (canonical_roundtrip ks hm)
      · simp [extractAt, hc]
        by_cases hl : i < locals.length
        · simp [hl, Plan.run, Plan.bound, Operation.run]
        · simp [hl, Plan.run, Plan.outer, Operation.run]
          omega
  | arr a b ia ib =>
      cases kt with
      | arr ka kb =>
          by_cases hc : cut = true ∧ eligible locals ctx (.arr a b) = true
          · simp [extractAt, hc]
            have ks : HasKind (locals ++ ctx) (.arr a b) .star :=
              eligible_star (.arr ka kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.arr a b) = some .star ∧
                  movable locals.length (.arr a b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hm := parts.2
            have _independent := (ProperCut.movable_iff ks).mp hm
            simpa [extractAt, hc, Plan.run, Plan.cut, Operation.run] using
              (canonical_roundtrip ks hm)
          · simp [extractAt, hc]
            rw [Plan.run_arr]
            have left := ia (locals := locals) (cut := true) ka
            have right := ib (locals := locals) (cut := true) kb
            rw [left, right]
  | all k b ih =>
      cases kt with
      | all kb =>
          by_cases hc : cut = true ∧ eligible locals ctx (.all k b) = true
          · simp [extractAt, hc]
            have ks : HasKind (locals ++ ctx) (.all k b) .star :=
              eligible_star (.all kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.all k b) = some .star ∧
                  movable locals.length (.all k b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hm := parts.2
            have _independent := (ProperCut.movable_iff ks).mp hm
            simpa [extractAt, hc, Plan.run, Plan.cut, Operation.run] using
              (canonical_roundtrip ks hm)
          · simp [extractAt, hc]
            rw [Plan.run_all]
            have body := ih (locals := k :: locals) (cut := true) kb
            simpa [List.length_cons] using body
  | abs k b ih =>
      cases kt with
      | abs kb =>
          by_cases hc : cut = true ∧ eligible locals ctx (.abs k b) = true
          · simp [extractAt, hc]
            have ks : HasKind (locals ++ ctx) (.abs k b) _ :=
              eligible_star (.abs kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.abs k b) = some .star ∧
                  movable locals.length (.abs k b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hm := parts.2
            have _independent := (ProperCut.movable_iff ks).mp hm
            simpa [extractAt, hc, Plan.run, Plan.cut, Operation.run] using
              (canonical_roundtrip ks hm)
          · simp [extractAt, hc]
            rw [Plan.run_abs]
            have body := ih (locals := k :: locals) (cut := true) kb
            simpa [List.length_cons] using body
  | app f a ihf iha =>
      cases kt with
      | app kf ka =>
          by_cases hc : cut = true ∧ eligible locals ctx (.app f a) = true
          · simp [extractAt, hc]
            have ks : HasKind (locals ++ ctx) (.app f a) _ :=
              eligible_star (.app kf ka) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.app f a) = some .star ∧
                  movable locals.length (.app f a) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hm := parts.2
            have _independent := (ProperCut.movable_iff ks).mp hm
            simpa [extractAt, hc, Plan.run, Plan.cut, Operation.run] using
              (canonical_roundtrip ks hm)
          · simp [extractAt, hc]
            rw [Plan.run_app]
            have left := ihf (locals := locals) (cut := true) kf
            have right := iha (locals := locals) (cut := true) ka
            rw [left, right]

private theorem extractAt_children_kind
    (cut : Bool) (kt : HasKind (locals ++ ctx) t k) :
    ∀ u ∈ (extractAt cut locals ctx t).children, HasKind ctx u .star := by
  induction t generalizing locals k cut with
  | var i =>
      intro u hu
      by_cases hc : cut = true ∧ eligible locals ctx (.var i) = true
      · have ks : HasKind (locals ++ ctx) (.var i) .star := eligible_star kt hc.2
        have ck : HasKind ctx (canonical locals (.var i)) .star := canonical_kind ks
        have eq : u = canonical locals (.var i) := by
          simpa [extractAt, hc, Plan.cut] using hu
        subst u
        exact ck
      · by_cases hl : i < locals.length <;>
          simp [extractAt, hc, hl, Plan.bound, Plan.outer] at hu
  | arr a b ia ib =>
      cases kt with
      | arr ka kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.arr a b) = true
          · have ks : HasKind (locals ++ ctx) (.arr a b) .star :=
              eligible_star (.arr ka kb) hc.2
            have ck : HasKind ctx (canonical locals (.arr a b)) .star := canonical_kind ks
            have eq : u = canonical locals (.arr a b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            exact ck
          · simp [extractAt, hc] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact ia (locals := locals) (cut := true) ka u hu
            · exact ib (locals := locals) (cut := true) kb u hu
  | all k b ih =>
      cases kt with
      | all kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.all k b) = true
          · have ks : HasKind (locals ++ ctx) (.all k b) .star :=
              eligible_star (.all kb) hc.2
            have ck : HasKind ctx (canonical locals (.all k b)) .star := canonical_kind ks
            have eq : u = canonical locals (.all k b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            exact ck
          · simp [extractAt, hc] at hu
            exact ih (locals := k :: locals) (cut := true) kb u hu
  | abs k b ih =>
      cases kt with
      | abs kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.abs k b) = true
          · have ks : HasKind (locals ++ ctx) (.abs k b) _ :=
              eligible_star (.abs kb) hc.2
            have ck : HasKind ctx (canonical locals (.abs k b)) .star := canonical_kind ks
            have eq : u = canonical locals (.abs k b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            exact ck
          · simp [extractAt, hc] at hu
            exact ih (locals := k :: locals) (cut := true) kb u hu
  | app f a ihf iha =>
      cases kt with
      | app kf ka =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.app f a) = true
          · have ks : HasKind (locals ++ ctx) (.app f a) _ :=
              eligible_star (.app kf ka) hc.2
            have ck : HasKind ctx (canonical locals (.app f a)) .star := canonical_kind ks
            have eq : u = canonical locals (.app f a) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            exact ck
          · simp [extractAt, hc] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact ihf (locals := locals) (cut := true) kf u hu
            · exact iha (locals := locals) (cut := true) ka u hu

theorem children_kind
    (kt : HasKind (locals ++ ctx) t k) :
    ∀ u ∈ (extract locals ctx t).children, HasKind ctx u .star := by
  exact extractAt_children_kind false kt

/-! Raw tree size is unchanged by renaming.  A canonical child therefore has
the same size as the source subtree it closes, by the round-trip theorem. -/
def treeSize : Ty → Nat
  | .var _ => 1
  | .arr a b | .app a b => 1 + treeSize a + treeSize b
  | .all _ b | .abs _ b => 1 + treeSize b

theorem treeSize_rename (t : Ty) (r : Nat → Nat) :
    treeSize (t.rename r) = treeSize t := by
  induction t generalizing r <;> simp [treeSize, Ty.rename, *]

private theorem canonical_size
    (kt : HasKind (locals ++ ctx) t k)
    (movable_ok : ProperCut.movable locals.length t = true) :
    treeSize (canonical locals t) = treeSize t := by
  have hs := treeSize_rename (canonical locals t) (locals.length + ·)
  calc
    treeSize (canonical locals t) =
        treeSize ((canonical locals t).rename (locals.length + ·)) := hs.symm
    _ = treeSize (renameDepth locals.length (canonical locals t)) := by
      rw [renameDepth_eq_rename]
    _ = treeSize t := by rw [canonical_roundtrip kt movable_ok]

private theorem extractAt_children_le
    (cut : Bool) (kt : HasKind (locals ++ ctx) t k) :
    ∀ u ∈ (extractAt cut locals ctx t).children, treeSize u ≤ treeSize t := by
  induction t generalizing locals k cut with
  | var i =>
      intro u hu
      by_cases hc : cut = true ∧ eligible locals ctx (.var i) = true
      · have ks : HasKind (locals ++ ctx) (.var i) .star := eligible_star kt hc.2
        have parts :
            ProducersReadback.infer (locals ++ ctx) (.var i) = some .star ∧
              movable locals.length (.var i) = true := by
          simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
        have hs := canonical_size ks parts.2
        have eq : u = canonical locals (.var i) := by
          simpa [extractAt, hc, Plan.cut] using hu
        subst u
        simpa [hs]
      · by_cases hl : i < locals.length <;>
          simp [extractAt, hc, hl, Plan.bound, Plan.outer] at hu
  | arr a b ia ib =>
      cases kt with
      | arr ka kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.arr a b) = true
          · have ks : HasKind (locals ++ ctx) (.arr a b) .star :=
              eligible_star (.arr ka kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.arr a b) = some .star ∧
                  movable locals.length (.arr a b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hs := canonical_size ks parts.2
            have eq : u = canonical locals (.arr a b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            simpa [hs]
          · simp [extractAt, hc] at hu
            rcases List.mem_append.mp hu with hu | hu
            · have h := ia (locals := locals) (cut := true) ka u hu
              simp [treeSize] at h ⊢
              omega
            · have h := ib (locals := locals) (cut := true) kb u hu
              simp [treeSize] at h ⊢
              omega
  | all k b ih =>
      cases kt with
      | all kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.all k b) = true
          · have ks : HasKind (locals ++ ctx) (.all k b) .star :=
              eligible_star (.all kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.all k b) = some .star ∧
                  movable locals.length (.all k b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hs := canonical_size ks parts.2
            have eq : u = canonical locals (.all k b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            simpa [hs]
          · simp [extractAt, hc] at hu
            have h := ih (locals := k :: locals) (cut := true) kb u hu
            simp [treeSize] at h ⊢
            omega
  | abs k b ih =>
      cases kt with
      | abs kb =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.abs k b) = true
          · have ks : HasKind (locals ++ ctx) (.abs k b) _ :=
              eligible_star (.abs kb) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.abs k b) = some .star ∧
                  movable locals.length (.abs k b) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hs := canonical_size ks parts.2
            have eq : u = canonical locals (.abs k b) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            simpa [hs]
          · simp [extractAt, hc] at hu
            have h := ih (locals := k :: locals) (cut := true) kb u hu
            simp [treeSize] at h ⊢
            omega
  | app f a ihf iha =>
      cases kt with
      | app kf ka =>
          intro u hu
          by_cases hc : cut = true ∧ eligible locals ctx (.app f a) = true
          · have ks : HasKind (locals ++ ctx) (.app f a) _ :=
              eligible_star (.app kf ka) hc.2
            have parts :
                ProducersReadback.infer (locals ++ ctx) (.app f a) = some .star ∧
                  movable locals.length (.app f a) = true := by
              simpa [eligible, Bool.and_eq_true, beq_iff_eq] using hc.2
            have hs := canonical_size ks parts.2
            have eq : u = canonical locals (.app f a) := by
              simpa [extractAt, hc, Plan.cut] using hu
            subst u
            simpa [hs]
          · simp [extractAt, hc] at hu
            rcases List.mem_append.mp hu with hu | hu
            · have h := ihf (locals := locals) (cut := true) kf u hu
              simp [treeSize] at h ⊢
              omega
            · have h := iha (locals := locals) (cut := true) ka u hu
              simp [treeSize] at h ⊢
              omega

private theorem extract_children_smaller
    (kt : HasKind (locals ++ ctx) t k) :
    ∀ u ∈ (extractAt false locals ctx t).children, treeSize u < treeSize t := by
  induction t generalizing locals k with
  | var i =>
      intro u hu
      by_cases hl : i < locals.length <;>
        simp [extractAt, hl, Plan.bound, Plan.outer] at hu
  | arr a b ia ib =>
      cases kt with
      | arr ka kb =>
          intro u hu
          simp [extractAt] at hu
          rcases List.mem_append.mp hu with hu | hu
          · have h := extractAt_children_le (ctx := ctx) (cut := true)
                (locals := locals) (k := .star) ka u hu
            simp [treeSize] at h ⊢
            omega
          · have h := extractAt_children_le (ctx := ctx) (cut := true)
                (locals := locals) (k := .star) kb u hu
            simp [treeSize] at h ⊢
            omega
  | all k b ih =>
      cases kt with
      | all kb =>
          intro u hu
          simp [extractAt] at hu
          have h := extractAt_children_le (ctx := ctx) (cut := true)
              (locals := k :: locals) (k := .star) kb u hu
          simp [treeSize] at h ⊢
          omega
  | abs k b ih =>
      cases kt with
      | abs kb =>
          intro u hu
          simp [extractAt] at hu
          have h := extractAt_children_le (ctx := ctx) (cut := true)
              (locals := k :: locals) kb u hu
          simp [treeSize] at h ⊢
          omega
  | app f a ihf iha =>
      cases kt with
      | app kf ka =>
          intro u hu
          simp [extractAt] at hu
          rcases List.mem_append.mp hu with hu | hu
          · have h := extractAt_children_le (ctx := ctx) (cut := true)
                (locals := locals) kf u hu
            simp [treeSize] at h ⊢
            omega
          · have h := extractAt_children_le (ctx := ctx) (cut := true)
                (locals := locals) ka u hu
            simp [treeSize] at h ⊢
            omega

theorem children_smaller
    (kt : HasKind (locals ++ ctx) t k) :
    ∀ u ∈ (extract locals ctx t).children, treeSize u < treeSize t := by
  exact extract_children_smaller kt

theorem run_extract
    (kt : HasKind (locals ++ ctx) t k) :
    Plan.run (extract locals ctx t) locals.length = t := by
  exact extractAt_run false kt

/-! A binder example: the proper child `A` is cut from `∀X:*. A → X` while
the local `X` remains in the operation.  The extracted child is closed over
the ambient context, and running the operation puts it back under the binder.
-/
def binderExample (a : Ty) : Ty := .all .star (.arr a (.var 0))

theorem binderExample_kind (a : Ty) (ha : HasKind [] a .star) :
    HasKind [] (binderExample a) .star := by
  exact .all (.arr (ProducersSyntax.omega_closed ha) (.var rfl))

theorem binderExample_roundtrip (a : Ty) (ha : HasKind [] a .star) :
    Plan.run (extract [] [] (binderExample a)) 0 = binderExample a := by
  exact run_extract (binderExample_kind a ha)

end FrontierResearch.Lowering.CanonicalCuts
