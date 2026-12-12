import FrontierResearch.Lowering.LiveApply
import FrontierResearch.Lowering.LiveChoice

/-! The full TLCA question as two typings of one closed normal term.
No bound on reduction rounds or on the internal Fω derivation is used. -/
namespace FrontierResearch.Lowering.LiveCollapse
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open ObserverVariable (K W K_W)
open LiveApply (chooser value copies shared)
open NonErasingControl (nonErasing)

abbrev D := Ty.arr W W
def P (x : Ty) := chooser x D W
def headType := Ty.arr (P (.var 1)) (.arr D (.var 0))
def V := Ty.all .star (.all .star (.arr headType (.var 0)))
def S := Ty.arr (P (P W)) (.arr D W)

private theorem kw : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem kp (k : HasKind d x .star) : HasKind d (P x) .star :=
  .arr k (.arr (.arr kw kw) (.arr (.arr kw kw) kw))

/-- The same two instances work at every L. -/
theorem instances (h : HasType [] g l V) :
    HasType [] g l S ∧ HasType [] g l (.arr S W) := by
  have inner := HasType.inst (.inst h kw) (.arr (.arr kw kw) kw)
  have outer := HasType.inst (.inst h (kp kw)) kw
  exact ⟨inner,outer⟩

theorem high (h : HasType [] [] l V) :
    HasType [] [] (.app l l) W ∧ HasType [] [] (.app Term.selfApp l) W := by
  obtain ⟨arg,fn⟩ := instances h
  have k := LocalKinding.proper h
  obtain ⟨right,left⟩ := instances (g := [V]) (.var (i := 0) rfl k)
  exact ⟨.app fn arg,.app (.lam k (.app left right)) h⟩

/-- The second argument p only needs its source typing. The first
argument A = λr b c.c K is independent of p. -/
theorem supply (h : HasType [] [] p D) : HasType [] [] (value p K) V := by
  let d := [Kind.star,Kind.star]
  have kd : HasKind d D .star := .arr kw kw
  have kh : HasKind d headType .star := .arr (kp (.var rfl)) (.arr kd (.var rfl))
  have op : HasType d [] p D := PointwiseSource.under_binder
    (PointwiseSource.under_binder h .star) .star
  have arg : HasType d [headType] (Subject.rename Nat.succ p) D :=
    SpliceOmega.typing_rename op _ (by simp)
  have k : HasType d (D :: D :: .var 1 :: [headType]) K W :=
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))
  have a : HasType d [headType] (LiveApply.selectArg (Subject.rename Nat.succ K)) (P (.var 1)) :=
    .lam (.var rfl) (.lam kd (.lam kd (.app (.var rfl kd) k)))
  exact .gen (.gen (.lam kh (.app (.app (.var rfl kh) a) arg)))

/-- One head variable, used once, with exactly two arguments. -/
def Shape (l : Term) : Prop :=
  freeWidth l = 0 ∧ redexes l = 0 ∧
  ∃ b c, l = .lam (.app (.app (.var 0) b) c) ∧
    occurrences 0 (.app (.app (.var 0) b) c) = 1

theorem shape (sc : freeWidth p = 0) (nf : redexes p = 0) : Shape (value p K) := by
  have move := IdentityOperator.ren_same p Nat.succ (by intro i hi; omega)
  have no := OneUnusedSplice.no_far_use p 0 (by omega)
  change Shape (.lam (.app (.app (.var 0) (LiveApply.selectArg (Subject.rename Nat.succ K)))
    (Subject.rename Nat.succ p)))
  rw [move]
  have closed : freeWidth (LiveApply.selectArg (Subject.rename Nat.succ K)) = 0 := by decide
  refine ⟨by simp [freeWidth,sc,closed],?_,_,_,rfl,?_⟩
  · change 0 + redexes p = 0
    omega
  · change 1 + occurrences 0 p = 1
    omega

/-- The call remains a single redex and its two immediate children
are the identical F₁-typable closed normal term. -/
theorem root (sc : freeWidth p = 0) (nf : redexes p = 0) (op : HasType [] [] p D) :
    Shape (value p K) ∧ F1.Typable (value p K) ∧ redexes (copies p K) = 1 ∧
    redexes (shared p K) = 1 ∧ HasType [] [] (copies p K) W ∧ HasType [] [] (shared p K) W := by
  have ok := shape sc nf
  have norm := ok.2.1
  exact ⟨ok,NormalHead.develop_to_normal_typable (.refl _) norm,
    by change 1 + redexes (value p K) + redexes (value p K) = 1; rw [norm],
    by change 1 + redexes (value p K) = 1; rw [norm],high (supply op)⟩

def Collapse := ∀ m, Omega.Typable m → F1.Typable m

def HasPair (l : Term) :=
  ∃ r s, F1.HasType [] [] l r ∧ F1.HasType [] [] l (.arr r s)

theorem pair_iff (sc : freeWidth l = 0) : HasPair l ↔ F1.Typable (.app l l) := by
  rw [LiveShare.copied]
  unfold LiveShare.Pair
  rw [sc]
  exact ⟨fun ⟨r,s,hr,hf⟩ => ⟨r,s,hf,hr⟩,fun ⟨r,s,hf,hr⟩ => ⟨r,s,hr,hf⟩⟩

/-- Sharing changes nothing on this family. An arbitrary pair already
supplies a typing of p K, which the closed combinator replays. -/
theorem shared_iff :
    F1.Typable (copies p K) ↔ F1.Typable (shared p K) :=
  LiveApply.low.2.trans LiveApply.low.1.symm

theorem projection_iff : Collapse ↔
    ∀ p, freeWidth p = 0 → redexes p = 0 → nonErasing p = true →
      HasType [] [] p D → F1.Typable (shared p K) := by
  constructor
  · intro all p _ _ _ op
    exact all _ ⟨[],[],W,by simp,(high (supply op)).2⟩
  · intro test
    apply collapse_iff_applications.mpr
    intro p sc nf ne op
    exact LiveApply.low.1.mp (test p sc nf ne op)

/-- The fixed source type V and this restricted head syntax suffice.
Neither target type is prescribed. The typings can be chosen separately. -/
theorem shape_iff : Collapse ↔
    ∀ l, Shape l → HasType [] [] l V → HasPair l := by
  constructor
  · intro all l ok h
    exact (pair_iff ok.1).mpr (all _ ⟨[],[],W,by simp,(high h).1⟩)
  · intro test
    apply projection_iff.mpr
    intro p sc nf _ op
    have ok := shape sc nf
    exact shared_iff.mp ((pair_iff ok.1).mp (test _ ok (supply op)))

/-- Equivalent form without the restriction on the head variable. -/
theorem normal_iff : Collapse ↔
    ∀ l, freeWidth l = 0 → redexes l = 0 → HasType [] [] l V → HasPair l := by
  constructor
  · intro all l sc _ h
    exact (pair_iff sc).mpr (all _ ⟨[],[],W,by simp,(high h).1⟩)
  · exact fun test => shape_iff.mpr fun l ok => test l ok.1 ok.2.1

end FrontierResearch.Lowering.LiveCollapse
