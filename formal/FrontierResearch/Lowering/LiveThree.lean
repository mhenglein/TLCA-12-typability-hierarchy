import FrontierResearch.Lowering.LiveBound

/-! At most three arguments at each identity input suffice for exact
lowering. Four at just the last input recover all of TLCA #12. -/
namespace FrontierResearch.Lowering.LiveThree
open Problem5 Problem5.Omega SingleRedex FixedOperator
open LiveBound
open LiveCollapse (D Collapse)
open LiveComponents (B spine)
open ObserverVariable (K W)
open LiveLast (I Test head core)
open NormalSpine (ProperCtx)

/-- The body is under t, s, r, in that order. -/
def Short (m : Term) := count 0 0 m ≤ 3 ∧ count 1 0 m ≤ 3

def Four (v : Term) :=
  ∃ m, v = .lam (.lam (.lam m)) ∧ count 0 0 m = 4 ∧ count 1 0 m = 0

private theorem kw : F1.HasKind d W .star :=
  F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])

private theorem kd : F1.HasKind d D .star := .arr kw kw

private theorem sourceBody (src : HasType [] [] (.lam (.lam (.lam m))) B) :
    HasType [.star] [D,D,.var 0] m W := by
  have x : HasKind [.star] (.var 0) .star := .var rfl
  have k : HasKind [.star] D .star := F1.Embedding.hasKind_embed kd
  have w : HasKind [.star] W .star := F1.Embedding.hasKind_embed kw
  have r := IdentityLookup.body_at_arrow (NormalInversion.lambda_all src)
    (by simp) x (.arr k (.arr k w))
  have wf : ProperCtx [.star] [.var 0] := wfCons x (by simp [ProperCtx])
  have s := IdentityLookup.body_at_arrow r wf k (.arr k w)
  exact IdentityLookup.body_at_arrow s (wfCons k wf) k w

private theorem fits (ok : Short m) :
    Fits [.star] [D,D,.var 0] [D,D,.var 0] m := by
  intro i t look
  match i with
  | 0 => cases look; exact ⟨_,rfl,.keep .refl ok.1⟩
  | 1 => cases look; exact ⟨_,rfl,.keep .refl ok.2⟩
  | 2 => cases look; exact ⟨_,rfl,.atom .refl (.var rfl)⟩
  | _ + 3 => simp at look

/-- Neither a use count of one nor a prior F₁ derivation is needed.
The exact source scheme works again. -/
theorem lower (nf : redexes m = 0) (ok : Short m)
    (src : HasType [] [] (.lam (.lam (.lam m))) B) :
    F1.HasType [] [] (.lam (.lam (.lam m))) B := by
  have k : HasKind [.star] D .star := F1.Embedding.hasKind_embed kd
  have wf : ProperCtx [.star] [D,D,.var 0] :=
    wfCons k (wfCons k (wfCons (.var rfl) (by simp [ProperCtx])))
  exact .gen (.lam (.var rfl) (.lam kd (.lam kd
    (projection wf (fits ok) nf (sourceBody src)))))

theorem finish (h : F1.HasType [] [] v B) :
    F1.HasType [] [] (spine v I) W ∧
    F1.HasType [] [] (.app (.app (.app Term.selfApp v) I) I) W := by
  have kb := F1.Boundary.typing_is_proper h
  have i : F1.HasType [] [] I D := .lam kw (.var rfl kw)
  have x : F1.HasType [] [B] (.var 0) B := .var rfl kb
  have f : F1.HasType [] [B] (.var 0) (.arr B (.arr D (.arr D W))) := .inst x kb
  have g : F1.HasType [] [] v (.arr B (.arr D (.arr D W))) := .inst h kb
  exact ⟨.app (.app (.app g h) i) i,.app (.app (.app (.lam kb (.app f x)) h) i) i⟩

/-- The two variants of the last-identity test both return W. -/
theorem short (test : Test v) (shape : ∃ m, v = .lam (.lam (.lam m)) ∧ Short m) :
    F1.HasType [] [] (spine v I) W ∧
    F1.HasType [] [] (.app (.app (.app Term.selfApp v) I) I) W := by
  obtain ⟨m,rfl,bound⟩ := shape
  exact finish (lower test.1.2.1 bound test.2.1)

private theorem absent (m : Term) (i p : Nat) (sc : freeWidth m ≤ i) :
    count i p m = 0 := by
  induction m generalizing i p with
  | var j =>
    have ne : i ≠ j := by simp only [freeWidth] at sc; omega
    simp [count,ne]
  | lam b ih =>
    simp only [freeWidth] at sc
    exact ih (i+1) 0 (by omega)
  | app f u ihf ihu =>
    simp only [freeWidth] at sc
    simp [count,ihf _ _ (Nat.max_le.mp sc).1,ihu _ _ (Nat.max_le.mp sc).2]

theorem counts (sc : freeWidth p = 0) : Four (head p K) := by
  have move : Subject.rename Nat.succ p = p :=
    IdentityOperator.ren_same p _ (by intro i hi; omega)
  refine ⟨core p K,rfl,?_,?_⟩
  all_goals
    unfold core
    change count _ _ (.app (.app (.app (.app (.var 0) K)
      (Subject.rename Nat.succ (Subject.rename Nat.succ (Subject.rename Nat.succ p))))
      (LiveLast.pair (.var 2) (.var 1))) K) = _
    have zero : ∀ i, count i 0 p = 0 := fun i => absent p i 0 (by omega)
    simp only [move,count,zero,if_true]
    decide

theorem copies_iff : Collapse ↔ ∀ v, Test v → Four v → F1.Typable (spine v I) := by
  constructor
  · exact fun all v test _ => LiveLast.collapse_iff.mp all v test
  · intro haveFour
    apply collapse_iff_applications.mpr
    intro p sc nf _ hp
    exact (LiveLast.low (f := p) (u := K)).2.mp
      (haveFour _ (LiveLast.witness sc nf hp) (counts sc))

theorem shared_iff : Collapse ↔ ∀ v, Test v → Four v →
    F1.Typable (.app (.app (.app Term.selfApp v) I) I) := by
  constructor
  · exact fun all v test _ => LiveLast.shared_iff.mp all v test
  · intro haveFour
    apply collapse_iff_applications.mpr
    intro p sc nf _ hp
    exact (LiveLast.low (f := p) (u := K)).1.mp
      (haveFour _ (LiveLast.witness sc nf hp) (counts sc))

end FrontierResearch.Lowering.LiveThree
