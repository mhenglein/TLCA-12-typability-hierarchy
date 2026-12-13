import TLCA12.SchemeSplit
import TLCA12.SchemeDetector

/-!
An exact combinatorial criterion for interfaces described by words
in shared, partially commuting endosubstitutions. No rank bound on
term-variable declarations is imposed besides the constructor order.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {r : Nat} {D : Alphabet X} {u v : List X}
  {us : List (List X)} {t : Tm}

private theorem realize (M : Detector D)
    (hi : ∀ u ∈ us, M.no (M.run u)) (ho : M.yes (M.run v)) :
    Split D r us v := by
  classical
  intro A B a b
  let label (q : M.Q) := if M.yes q then some B else if M.no q then some A else none
  have yes {q} (h : M.yes q) : label q = some B := ite_eq_left h
  have no {q} (h : M.no q) : label q = some A := by
    simp [label,show ¬ M.yes q from fun e => M.disjoint q e h,h]
  have valid (q : M.Q) (T) (h : label q = some T) : T.Fits r := by
    unfold label at h
    split at h
    · cases h; exact b
    · split at h
      · cases h; exact a
      · contradiction
  have keep (q : M.Q) (x : X) (T) (h : label q = some T) :
      label (M.move q x) = some T := by
    unfold label at h
    split at h
    next e => cases h; exact yes (M.keepYes q x e)
    next =>
      split at h
      next e => cases h; exact no (M.keepNo q x e)
      next => contradiction
  let F : Machine D r :=
    ⟨M.Q,M.enum,M.all,M.start,M.move,M.swap,label,valid,keep⟩
  obtain ⟨V,S,P,p,h⟩ := F.realize
  exact ⟨V,S,P,p,fun u hu => h u A (no (hi u hu)),h v B (yes ho)⟩

variable [DecidableEq X]

/-- On some dependent pair of letters, the projections must disagree
before either ends. The pair may be different for each input. -/
def Free (D : Alphabet X) (us : List (List X)) (v : List X) :=
  ∀ u ∈ us, ¬ Compatible D u v

theorem separation (D : Alphabet X) (us : List (List X)) (v : List X) (r : Nat) :
    Split D r us v ↔ Free D us v := by
  refine ⟨fun s _ mem => obstruct s mem,?_⟩
  intro h
  obtain ⟨M,ho,hi⟩ := detector h
  exact realize M hi ho

theorem sameOrder (h : Free D us v) (r : Nat) (t : Tm) :
    Pattern D r us v t ↔ Ordinary r us.length t :=
  instantiate ((separation D us v r).mpr h)

theorem sameArrow (h : ¬ Compatible D u v) (r : Nat) (t : Tm) :
    Arrow D r u v t ↔ SomeArrow r t :=
  arrow ((separation D [u] v r).mpr (by simpa [Free]))

theorem strict (bad : ¬ Free D us v) (j : Nat) :
    ∃ b, Tm.Normal b ∧ Ordinary 0 us.length b ∧
      ∀ r, Pattern D r us v b ↔ j < r := by
  classical
  have hit : ∃ u ∈ us, Compatible D u v := by
    apply Classical.byContradiction
    exact fun miss => bad (fun u e yes => miss ⟨u,e,yes⟩)
  obtain ⟨u,e,h⟩ := hit
  exact hard e h j

/-- Allow all Fω typings as inputs on the positive side. The negative
side needs only normal programs typable at the next order. -/
theorem criterion (D : Alphabet X) (us : List (List X)) (v : List X) (hr : 1 ≤ r) :
    (∀ t, (∃ i, Pattern D i us v t) → Pattern D r us v t) ↔ Free D us v := by
  constructor
  · intro drop
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,_,_,e⟩ := strict bad r
    exact Nat.lt_irrefl _ ((e r).mp (drop b ⟨r+1,(e _).mpr (Nat.lt_succ_self _)⟩))
  · rintro h t ⟨_,f⟩
    obtain ⟨V,Γ,A,n,g⟩ := forget f
    exact (sameOrder h r t).mpr (descend ⟨V,Γ,A,n,g.omega⟩ hr)

theorem arrowCriterion (D : Alphabet X) (u v : List X) (hr : 1 ≤ r) :
    (∀ t, (∃ i, Arrow D i u v t) → Arrow D r u v t) ↔ ¬ Compatible D u v := by
  constructor
  · intro drop h
    have big := (exactOrder h (r+1) r).mpr (Nat.lt_succ_self _)
    exact Nat.lt_irrefl _ ((exactOrder h r r).mp (drop _ ⟨r+1,big⟩))
  · rintro h t ⟨i,e⟩
    exact (sameArrow h r t).mpr (someArrowDown ((sameArrow h i t).mp e) hr)

end TLCA12.Scheme
