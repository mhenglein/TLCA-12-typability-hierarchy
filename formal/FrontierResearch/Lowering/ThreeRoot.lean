import FrontierResearch.Lowering.ThreeSpine
import FrontierResearch.Lowering.ThreeDelay

/-! A bare three-round failure for existential typing can be chosen
with every proper part and every immediate reduct typable. The raw
source need not have a derivation in any given system. -/
namespace FrontierResearch.Lowering.ThreeRoot
open Problem5 Problem5.Omega Subject SubjectPreservation FixedOperator SingleRedex
open CriticalDemands (context Common requests_of_reduct)
open FreeHeadLowering (bottom)
open Sweep (Path run step)
open ThreeSpine (Bare)
open CriticalHead (Below)
open NormalHead (Develop)

private theorem wf (k : Nat) : WellFormed [] (context k) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl)

/-- The marked typing of just one surviving copy supplies an argument
type, even when that copy occurs beneath other term or type binders. -/
theorem argument (used : 0 < occurrences 0 b) (low : F1.Typable (inst b a)) :
    F1.Typable a := by
  obtain ⟨_,h⟩ := CriticalHead.common_context low (Nat.le_refl _)
  obtain ⟨xs,r⟩ := requests_of_reduct (b := b) (u := a) (vs := []) h
  obtain ⟨len,each,_⟩ := r.result trivial
  cases xs with
  | nil => exact (Nat.ne_of_gt used len.symm).elim
  | cons p _ => exact ⟨[],_,p,trivial,wf _,each p (by simp)⟩

/-- A normal argument to Δ already meets the self-call test. -/
theorem self (p : Path 3 (.app Term.selfApp a) w) (nf : redexes w = 0)
    (na : redexes a = 0) : F1.Typable (.app Term.selfApp a) := by
  have copy : step (.app Term.selfApp a) = .app a a := by
    change inst ThreeDelay.body (step a) = _
    rw [NestDepth.still na (Sweep.develops _)]
    rfl
  obtain ⟨n,d,rest⟩ := p
  have two := Sweep.strip rest nf (Sweep.triangle d)
  rw [copy] at two
  by_cases ne : NestDepth.Neutral a
  · have small : redexes (run 2 (.app Term.selfApp a)) = 0 := by
      rw [run,copy,run,run]
      have norm := NestDepth.make_app ne na na
      rw [NestDepth.still norm (Sweep.develops _)]
      exact norm
    have typed := ThreeUniform.standard (ThreeCore.two_good ⟨_,d,rest⟩ nf small) nf
    exact ⟨[],_,_,trivial,wf _,typed⟩
  obtain ⟨c,rfl⟩ := Classical.not_forall.mp ne |>.imp fun c h => Classical.byContradiction h
  have used := SweepSafe.positive two nf (.beta (b := c) (v := .lam c))
  have exposed : step (.app (.lam c) (.lam c)) = inst c (.lam c) := by
    have fixed : step c = c := NestDepth.still na (Sweep.develops c)
    rw [step,step,fixed,if_pos used]
  have eligible : SelfClient.Eligible c := by
    obtain ⟨_,s,path⟩ := two
    have last := Sweep.strip path nf (Sweep.triangle s)
    rw [exposed] at last
    obtain ⟨_,dev,rfl⟩ := last
    exact ⟨_,dev,nf⟩
  obtain ⟨t,rep,use⟩ := SelfClient.own_tests (b := c) na used eligible
  obtain ⟨ht,_⟩ := use [] (freeWidth (.lam c)) (Nat.le_succ _) (by simp)
  have kt := F1.Boundary.typing_is_proper ht
  obtain ⟨r,xx⟩ := rep.once (g := t :: context (freeWidth (.lam c)+1))
    (f := .var 0) (.var rfl kt)
  exact ⟨[],_,r,trivial,wf _,.app (.lam kt xx) ht⟩

def Smaller (m : Term) := ∀ {n}, Below n m → F1.Typable n

/-- Descend only if some immediate reduct still fails. The root
contractum stays typable through steps in the body or any of the
argument's copies. Subterms need no independent round hypothesis. -/
private theorem descend (sn : TermCandidates.Strong m) (eq : m = .app (.lam b) a)
    (p : Path 3 m w) (nf : redexes w = 0)
    (low : F1.Typable (inst b a)) (bad : ¬ F1.Typable m) :
    ∃ c u, Path 3 (.app (.lam c) u) w ∧ Smaller (.app (.lam c) u) ∧
      ¬ F1.Typable (.app (.lam c) u) := by
  induction sn generalizing b a with
  | intro m _ ih =>
    subst m
    by_cases ok : ∀ {n}, Step (.app (.lam b) a) n → F1.Typable n
    · refine ⟨b,a,p,?_,bad⟩
      intro n sub
      cases sub with
      | step s => exact ok s
      | function => exact CriticalHead.lambda_of_body (CriticalSpine.body_of_contractum low)
      | argument => exact argument (SweepSafe.positive p nf .beta) low
    apply Classical.byContradiction
    intro none
    apply ok
    intro n s
    apply Classical.byContradiction
    intro fail
    have q := SweepSafe.keep p nf s
    have next := @ih n s
    apply none
    cases s with
    | beta => exact (fail low).elim
    | left op =>
      cases op with
      | lam d =>
        exact next rfl q (CriticalSpine.after low (.cons (TermCandidates.subst_step d (one a))
          (.refl _))) fail
    | right d =>
      apply next rfl q _ fail
      apply CriticalSpine.after low
      apply CriticalSpine.allCopies
      rintro (_|i)
      · exact .cons d (.refl _)
      · exact .refl _

/-- The two types are both inhabited. The first can summarize an
earlier prefix of requests, so it need not be a literal occurrence. -/
def Conflict (a : Term) :=
  ∃ k p q, F1.HasType [] (context k) a p ∧ F1.HasType [] (context k) a q ∧
    ¬ Common k a [p,q]

private theorem conflict (arg : F1.Typable a) (low : F1.Typable (inst b a))
    (bad : ¬ F1.Typable (.app (.lam b) a)) : Conflict a := by
  let k := max (freeWidth a) (freeWidth (inst b a))
  obtain ⟨_,seed⟩ := CriticalHead.common_context arg (n := k) (Nat.le_max_left ..)
  obtain ⟨_,typed⟩ := CriticalHead.common_context low (n := k) (Nat.le_max_right ..)
  obtain ⟨xs,r⟩ := requests_of_reduct (b := b) (u := a) (vs := []) typed
  obtain ⟨_,each,replay⟩ := r.result trivial
  have no : ¬ Common k a xs := by
    rintro ⟨p,h,uses⟩
    exact bad ⟨[],_,_,trivial,wf k,replay h uses⟩
  obtain ⟨before,q,after,rfl,⟨p,h,serves⟩,miss⟩ := CriticalDemands.first_conflict seed no
  exact ⟨k,p,q,h,each q (by simp),miss h serves⟩

/-- Necessary conditions only. In particular a conflict by itself
does not rule out choosing a different typing of the contractum. -/
def Test (b a w : Term) :=
  Bare b a w ∧ Smaller (.app (.lam b) a) ∧ ThreeCore.Hard (.app (.lam b) a) ∧
    2 ≤ FreeArgumentDemands.count 0 b ∧ ¬ FreeOperand.AtBottom a ∧
    Conflict a ∧ (redexes a = 0 → b ≠ ThreeDelay.body)

private theorem test (p : Path 3 (.app (.lam b) a) w) (nf : redexes w = 0)
    (ok : Smaller (.app (.lam b) a)) (bad : ¬ F1.Typable (.app (.lam b) a)) : Test b a w := by
  have part := ok .argument
  have low := ok (.step (.beta b a))
  have hard : ThreeCore.Hard (.app (.lam b) a) := ThreeCore.hard p nf bad (fun s => ok (.step s))
  obtain ⟨many,no,_⟩ := hard .beta
  refine ⟨⟨p,nf,?_,many,no⟩,ok,hard,?_,?_,conflict part low bad,?_⟩
  · intro small
    have typed := ThreeUniform.standard (ThreeCore.two_good p nf small) nf
    exact bad ⟨[],_,_,trivial,wf _,typed⟩
  · apply Classical.byContradiction
    intro few
    exact bad ((FreeArgumentDemands.typable_iff (b := b) (u := a) (vs := [])
      (by omega)).mpr ⟨low,part⟩)
  · intro bot
    exact bad (FreeOperand.apply_at_bottom bot (ok .function))
  · rintro na rfl
    exact bad (self p nf na)

/-- A reduction of Q186 without any Fω premise. -/
theorem typable_iff : (∀ m, SelfSteps.Three m → F1.Typable m) ↔
    ∀ {b a w}, Test b a w → F1.Typable (.app (.lam b) a) := by
  constructor
  · intro h b a w t
    exact h _ (Sweep.three_iff.mp (Sweep.normal_iff.mpr ⟨_,t.1.1,t.1.2.1⟩))
  · intro check
    apply ThreeSpine.typable_iff.mpr
    intro b a w bare _ low
    apply Classical.byContradiction
    intro bad
    have sn := SweepStrong.strong bare.1 bare.2.1
    obtain ⟨c,u,p,ok,fail⟩ := descend sn rfl bare.1 bare.2.1 low bad
    exact fail (check (test p bare.2.1 ok fail))

end FrontierResearch.Lowering.ThreeRoot
