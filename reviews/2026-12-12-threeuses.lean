import FrontierResearch

/-! Direct checks of the short-call theorem, the two-use reduction
and the one-use equivalence. -/
namespace FrontierResearch.Lowering.ThreeUsesReview
open Problem5 Problem5.Omega SingleRedex FixedOperator
open LiveBound LiveThree
open LiveCollapse (D)
open ObserverVariable (W K)
open FreeHeadLowering (bottom)
open LiveComponents (B spine)
open LiveLast (I T Test)
open NormalSpine (ProperCtx)
open NonErasingControl (nonErasing)

private theorem kw : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
private theorem kd : HasKind d D .star := .arr kw kw
private theorem k : HasType d g K W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))

/- Each call is counted individually. The binder in the right child
is fresh, even when its index is the same as an outer head. -/
private def call (n : Nat) := Splice.apps (.var 0) (List.replicate n K)

example : [0,1,2,3,4].map (fun n => count 0 0 (call n)) = [0,1,2,3,4] := by decide
example : count 0 0 (.lam (call 4)) = 0 ∧ count 0 0 (.lam (.app (.var 1) K)) = 1 := by decide

/- h K K K K is beyond the budget but has an ordinary F₁ derivation.
The theorem supplies a sufficient test only. -/
private theorem kw' : F1.HasKind d W .star :=
  F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])
private theorem kd' : F1.HasKind d D .star := .arr kw' kw'
example : F1.HasType [] [D] (call 4) D := by
  have u := IdentityOperator.k_first [] [D]
  have one : F1.HasType [] [D] (call 1) W := .app (.var rfl kd') u
  have pick : F1.HasType [] [D] (call 1) (.arr W (.arr W W)) := .inst (.inst one kw') kw'
  have three : F1.HasType [] [D] (call 3) W := .app (.app pick u) u
  exact .app (.inst (.inst three kw') kw') u

/- h (h (r K z)) x with h:D, x:X, r:W and z at a quantified
higher-order type. The discarded z is used and its declaration changes. -/
private abbrev X := Ty.var 0
private abbrev H := Kind.arr (.arr .star .star) .star
private abbrev obs := Ty.app (.var 0) (.abs .star (.var 0))
private abbrev A := Ty.all H (.arr obs obs)
private abbrev g := [D,X,W,A]
private abbrev out := [D,X,W,bottom]
private def n := Term.app (.var 0) (.app (.var 0) (.app (.app (.var 2) K) (.var 3)))
private def m := Term.app n (.var 1)
private theorem kA : HasKind [.star] A .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs (.var rfl))))
private theorem kx : HasKind [.star] X .star := .var rfl
private theorem wf : ProperCtx [.star] g :=
  wfCons kd (wfCons kx (wfCons kw (wfCons kA (by simp [ProperCtx]))))

private theorem mixed : HasType [.star] g n W := by
  have r : HasType [.star] g (.var 2) W := .var rfl kw
  have pick : HasType [.star] g (.var 2) (.arr W (.arr A W)) := .inst (.inst r kw) kA
  have h : HasType [.star] g (.var 0) D := .var rfl kd
  exact .app h (.app h (.app (.app pick k) (.var rfl kA)))

private theorem mixedFit {e} (h : count 0 0 e ≤ 3) (r : count 2 0 e ≤ 2) : Fits [.star] g out e := by
  intro i t look
  match i with
  | 0 => cases look; exact ⟨_,rfl,.keep .refl h⟩
  | 1 => cases look; exact ⟨_,rfl,.atom .refl (.var rfl)⟩
  | 2 => cases look; exact ⟨_,rfl,.project .refl r⟩
  | 3 => cases look; exact ⟨_,rfl,.erase⟩
  | _+4 => simp at look

example : F1.HasType [.star] out n W :=
  projection wf (mixedFit (by decide) (by decide)) (by decide) mixed

example : F1.HasType [.star] out m (.arr X X) := by
  have choose : HasType [.star] g n (.arr X (.arr X X)) := .inst (.inst mixed kx) kx
  have hi : HasType [.star] g m (.arr X X) := .app choose (.var rfl kx)
  exact chain wf (mixedFit (by decide) (by decide)) (by decide) hi (.arrow .atom)

private def discard := Term.app (.app (.app (.var 0) K) K) (.app (.var 1) K)
example : F1.HasType [] [D,D] discard W := by
  have a : HasType [] [D,D] (.app (.var 0) K) W := .app (.var rfl kd) k
  have b : HasType [] [D,D] (.app (.var 1) K) W := .app (.var rfl kd) k
  have src : HasType [] [D,D] discard W := .app (.app (.inst (.inst a kw) kw) k) b
  apply projection (wfCons kd (wfCons kd (by simp [ProperCtx]))) _ (by decide) src
  intro i t look
  match i with
  | 0 | 1 => cases look; exact ⟨_,rfl,.keep .refl (by decide)⟩
  | _+2 => simp at look

/- λr s t.t K K (λg.g r s) uses every displayed binder once.
Both B and the inadequate initial scheme T are inhabited at the same term. -/
private def pair := Term.lam (.app (.app (.var 0) (.var 3)) (.var 2))
private def last := Term.app (.app (.app (.var 0) K) K) pair
private def v := Term.lam (.lam (.lam last))
private abbrev Q := Ty.arr (.arr X (.arr D D)) D

private theorem store {a} : F1.HasType [.star] [a,D,X] pair Q :=
  .lam (.arr (.var rfl) (.arr kd' kd'))
    (.app (.app (.var rfl (.arr (.var rfl) (.arr kd' kd'))) (.var rfl (.var rfl))) (.var rfl kd'))

private theorem live : Test v := by
  have src : HasType [] [] v B := by
    apply HasType.gen
    apply HasType.lam (.var rfl)
    apply HasType.lam kd
    apply HasType.lam kd
    have a : HasType [.star] [D,D,X] (.app (.var 0) K) W := .app (.var rfl kd) k
    have pick : HasType [.star] [D,D,X] (.app (.var 0) K) (.arr W (.arr Q W)) :=
      .inst (.inst a kw) (LocalKinding.proper (F1.Embedding.hasType_embed (store (a := D))))
    exact .app (.app pick k) (F1.Embedding.hasType_embed store)
  have old : F1.HasType [] [] v T := by
    have z : F1.HasKind [.star] bottom .star := .all (.var rfl)
    have arg := IdentityOperator.k_first [.star] [bottom,D,X]
    have b : F1.HasType [.star] [bottom,D,X] (.var 0) bottom := .var rfl z
    have fn : F1.HasType [.star] [bottom,D,X] (.var 0) (.arr W (.arr W (.arr Q bottom))) :=
      .inst b (.arr kw' (.arr kw' (.arr (F1.Boundary.typing_is_proper (store (a := bottom))) z)))
    exact .gen (.lam (.var rfl) (.lam kd' (.lam z (.app (.app (.app fn arg) arg) store))))
  exact ⟨⟨by decide,by decide,last,rfl,by decide,by decide,by decide⟩,src,old⟩

example : count 0 0 last = 3 ∧ count 1 0 last = 0 := by decide
example : F1.HasType [] [] (spine v I) W ∧
    F1.HasType [] [] (.app (.app (.app Term.selfApp v) I) I) W :=
  LiveThree.short live ⟨last,rfl,by constructor <;> decide⟩
example : LiveThree.Four (LiveLast.head I K) := LiveThree.counts (p := I) (by decide)

/- The same r appears in a selected argument and the outer head. -/
private def twice := Term.app (.app (.var 0) (.app (.app (.var 0) K) K)) K
example : F1.HasType [] [] (.lam twice) D := by
  have r : HasType [] [W] (.var 0) W := .var rfl kw
  have pick : HasType [] [W] (.var 0) (.arr W (.arr W W)) := .inst (.inst r kw) kw
  have low : HasType [] [W] (.app (.app (.var 0) K) K) W := .app (.app pick k) k
  exact LiveGuard.two (.lam kw (.app (.app pick low) k)) (by decide) (by decide)

example : LiveGuard.AtThree (ProjectionGuard.guard 0 Nat.succ (FixedResultReduction.wrap I)) :=
  LiveGuard.guarded (F1.Embedding.hasType_embed (IdentityOperator.id_first [] []))

private theorem sample : F1.HasType [] [D] (.app (.var 0) K) W :=
  .app (.var rfl kd') (IdentityOperator.k_first _ _)
example : F1.HasType [] [D] (.app (LiveTwin.test (.var 0)) K) W :=
  (LiveTwin.first (p := .var 0) (by simp [SubjectPreservation.WellFormed,kd'])).mpr sample
example : F1.Typable I :=
  (LiveTwin.canonical_iff (u := I) (by decide)).mp
    ((LiveTwin.canonical_iff (u := I) (by decide)).mpr
      ⟨[],[],IdentityOperator.U,trivial,by simp,IdentityOperator.id_first [] []⟩)

example : LiveTwin.Twin (LiveTwin.body I) := by
  obtain ⟨_,nf,ne,twiceUses,size,_,used⟩ :=
    LiveTwin.shape (p := I) (by decide) (by decide) (by decide)
  have h : HasType [] [] I D := .lam kw (.var rfl kw)
  exact ⟨⟨nf,ne,size,LiveTwin.high h⟩,twiceUses,used⟩

example : ¬ HasType [] [] (.lam (.app (.app (.var 0) I) I)) D := by
  intro h
  apply LiveOnce.noZero (s := I) (t := I) (vs := []) h
  intro v mem
  have eq : v = I := by simpa using mem
  subst v
  exact ⟨by decide,by decide,by decide⟩

/- An inhabited #234 probe with a genuinely repeated inner variable.
s = λz.(z z) x is normal and every binder is used. -/
private def s := Term.lam (.app (.app (.var 0) (.var 0)) (.var 2))
private theorem individual : HasType Splice.D Splice.G (.app s I) Splice.X := by
  let U := IdentityOperator.U
  have u : HasKind Splice.D U .star := .all (.arr (.var rfl) (.var rfl))
  have z : HasType Splice.D (U :: Splice.G) (.var 0) U := .var rfl u
  have dup : HasType Splice.D (U :: Splice.G) (.app (.var 0) (.var 0)) U :=
    .app (.inst z u) z
  have val : HasType Splice.D (U :: Splice.G) (.app (.app (.var 0) (.var 0)) (.var 2)) Splice.X :=
    .app (.inst dup (.var (i := 1) rfl)) (.var (i := 2) rfl (.var rfl))
  exact .app (.lam u val) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

example : LiveGuard.AtThree (.lam (.lam (LiveOnce.probe s))) ∧
    occurrences 2 (LiveOnce.probe s) = 1 :=
  LiveOnce.probe_shape (by decide) (by decide) (by decide) individual

example : LiveOnce.One ↔ RelevantIdentity.Q056ExactAt := LiveOnce.one_iff
example : LiveOnce.OneAtThree ↔ RelevantIdentity.IdentityHeadAt :=
  LiveOnce.three_iff.trans LiveOnce.identity_iff

end FrontierResearch.Lowering.ThreeUsesReview
