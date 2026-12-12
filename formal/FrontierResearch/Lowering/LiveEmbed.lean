import FrontierResearch.Lowering.LiveTwo

/-! Putting a program inside a closed, active operand can preserve the
entire three-round question, even with the self-call at the root. -/
namespace FrontierResearch.Lowering.LiveEmbed
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open FixedResultReduction (abstractTerm argument_typable body_typable)
open FreeHeadLowering (bottom)
open BatchSpec (Active Returns)
open Sweep (Path run step)
open SelfSteps (Two Three)

/-- λx.λq.q (x q) m. The inserted program will be closed. -/
def body (m : Term) : Term := .lam (.app (.app (.var 0) (.app (.var 1) (.var 0))) m)
def operand (m : Term) : Term := .lam (body m)
def source (m : Term) : Term := .app Term.selfApp (operand m)
def middle (m : Term) : Term := .lam (.app (.app (.var 0) (.app (operand m) (.var 0))) m)
def result (m : Term) : Term := .lam (.app (.app (.var 0) (body m)) m)

private theorem stable (m : Term) (sc : freeWidth m ≤ k)
    (ok : ∀ i, i < k → s i = Term.var i) : subst s m = m := by
  induction m generalizing k s with
  | var i => exact ok i sc
  | lam m ih =>
    apply congrArg Term.lam
    apply ih (k := k+1) (s := lift s) (by simp only [freeWidth] at sc; omega)
    rintro (_|i) h
    · rfl
    · simp [lift,ok i (by omega),rename]
  | app f a l h =>
    rw [subst,l (Nat.le_trans (Nat.le_max_left ..) sc) ok,
      h (Nat.le_trans (Nat.le_max_right ..) sc) ok]

private theorem closed (sc : freeWidth m = 0) (s : Nat → Term) : subst s m = m :=
  stable m (Nat.le_of_eq sc) (fun i h => (Nat.not_lt_zero i h).elim)

theorem width (sc : freeWidth m = 0) : freeWidth (operand m) = 0 := by
  simp [operand,body,freeWidth,sc]

private theorem used (m : Term) : 0 < occurrences 0 (body m) := by
  simp [body,occurrences]; omega

theorem active (m : Term) : Active (operand m) ∧ Returns (operand m) := by
  refine ⟨?_,trivial⟩
  change redexes (inst (body m) Term.identity) ≠ 0
  change 1 + redexes (subst (lift (one Term.identity)) m) ≠ 0
  omega

private theorem first (d : Develop m n) : Develop (source m) (.app (operand n) (operand n)) :=
  .beta (B := ThreeDelay.body) (.refl _) (.lam (.lam (.app (.refl _) d))) (by decide)

private theorem second (d : Develop m n) (sc : freeWidth n = 0) :
    Develop (.app (operand m) (operand m)) (middle n) := by
  have shift : rename Nat.succ (operand n) = operand n := by
    rw [← VariableSpine.subst_vars]
    exact closed (width sc) _
  have eq : inst (body n) (operand n) = middle n := by
    change Term.lam (.app (.app (.var 0) (.app (rename Nat.succ (operand n)) (.var 0)))
      (subst (lift (one (operand n))) n)) = _
    rw [shift,closed sc]
    rfl
  rw [← eq]
  have b : Develop (body m) (body n) := .lam (.app (.refl _) d)
  exact .beta b (.lam b) (used _)

private theorem third (d : Develop m n) (sc : freeWidth n = 0) :
    Develop (middle m) (result n) := by
  have eq : inst (body n) (.var 0) = body n := by
    change Term.lam (.app (.app (.var 0) (.app (.var 1) (.var 0)))
      (subst (lift (one (.var 0))) n)) = _
    rw [closed sc]
    rfl
  have nested : Develop (.app (operand m) (.var 0)) (body n) := by
    rw [← eq]
    exact .beta (.lam (.app (.refl _) d)) (.var 0) (used _)
  exact .lam (.app (.app (.var 0) nested) d)

private theorem width_le (d : Develop m n) : freeWidth n ≤ freeWidth m := by
  have h := d.steps
  clear d
  induction h with
  | refl => exact Nat.le_refl _
  | cons a _ ih => exact Nat.le_trans ih (ThreeCore.scope a)

/-- A three-round program runs in both copies during the same three
rounds as the enclosing self-call. -/
theorem path (sc : freeWidth m = 0) (d : Path 3 m w) (nf : redexes w = 0) :
    Path 3 (source m) (result w) ∧ redexes (result w) = 0 := by
  obtain ⟨n,l,u,h,v,r,rfl⟩ := d
  have su : freeWidth u = 0 := by have := width_le l; have := width_le h; omega
  have sw : freeWidth v = 0 := by have := width_le r; omega
  refine ⟨⟨_,first l,_,second h su,_,third r sw,rfl⟩,?_⟩
  simp only [result,body,redexes,nf]
  rfl

theorem counts (k : Nat) (m : Term) :
    redexes (run k (operand m)) = redexes (run k m) := by
  induction k generalizing m with
  | zero => exact Nat.zero_add _
  | succ k ih => exact ih (step m)

theorem extract (h : F1.Typable (source m)) : F1.Typable m :=
  argument_typable (body_typable (body_typable (argument_typable h)))

/-- A successful self-application cannot hide an operand that needs
more than three parallel rounds. -/
theorem operand_three (p : Three (.app Term.selfApp a)) : Three a := by
  obtain ⟨b,c,w,d,h,r,nw⟩ := p
  have two := LiveSelf.copies (w := w) (a := a) ⟨_,d,_,h,_,r,rfl⟩ nw
  have go : ∀ A, Path 2 (.app A A) w → Two A := by
    intro A pp
    have path := pp
    obtain ⟨_,l,s,u,rfl⟩ := pp
    by_cases ne : NestDepth.Neutral A
    · exact (SelfSteps.split ne ⟨_,_,l,u,nw⟩).2
    obtain ⟨b,rfl⟩ := (Classical.not_forall.mp ne).imp fun _ h => Classical.byContradiction h
    have use := SweepSafe.positive path nw (.beta (b := b) (v := .lam b))
    have keep := Nat.lt_of_lt_of_le use (Sweep.grows (Sweep.develops b) 0)
    have last := Sweep.strip (k := 1) (w := s) ⟨_,u,rfl⟩ nw (Sweep.triangle l)
    rw [step,step,if_pos keep] at last
    obtain ⟨_,fin,rfl⟩ := last
    obtain ⟨t,to_t,good⟩ := RoundPairSupport.support (fun _ => bottom) keep fin ⟨nw,by simp⟩
    exact ⟨_,t,.lam (Sweep.develops b),to_t,good.1⟩
  obtain ⟨u,v,l,last,nf⟩ := go _ two
  exact ⟨_,u,v,Sweep.develops a,l,last,nf⟩

private theorem closing (n : Nat) (m : Term) :
    freeWidth (abstractTerm n m) = freeWidth m - n ∧
    redexes (abstractTerm n m) = redexes m ∧
    step (abstractTerm n m) = abstractTerm n (step m) ∧
    (F1.Typable (abstractTerm n m) → F1.Typable m) := by
  induction n generalizing m with
  | zero => exact ⟨rfl,rfl,rfl,id⟩
  | succ n ih =>
    obtain ⟨sc,nf,d,h⟩ := ih (.lam m)
    exact ⟨by rw [abstractTerm,sc,freeWidth]; omega,nf,d,fun low => body_typable (h low)⟩

private theorem close_rounds (n k : Nat) (m : Term) :
    redexes (run k (abstractTerm n m)) = redexes (run k m) := by
  induction k generalizing m with
  | zero => exact (closing n m).2.1
  | succ k ih => rw [run,(closing n m).2.2.1]; exact ih _

def ExactThree (m : Term) := Three m ∧ ¬ Two m

def Target (a : Term) : Prop :=
  freeWidth a = 0 ∧ Active a ∧ Returns a ∧ ExactThree a ∧ Three (.app Term.selfApp a)

/-- Even closed, active, returning operands needing all three rounds
test the entire unrestricted three-round conjecture. -/
theorem reduces (high : Three m) (bad : ¬ F1.Typable m) :
    ∃ a, Target a ∧ ¬ F1.Typable (.app Term.selfApp a) := by
  let n := freeWidth m
  let u := abstractTerm n m
  have sc : freeWidth u = 0 := (closing n m).1.trans (Nat.sub_self _)
  have ok := Sweep.three_iff.mpr high
  have triple : Three u := Sweep.three_iff.mp ((close_rounds n 3 m).trans ok)
  have needed : ¬ Two m := by
    rintro ⟨_,_,h,l,nf⟩
    exact bad (RoundPair.typable h l nf)
  have a3 : Three (operand u) := Sweep.three_iff.mp
    ((counts 3 u).trans (Sweep.three_iff.mpr triple))
  have need : ¬ Two (operand u) := fun h => needed (Sweep.two_iff.mp
    ((close_rounds n 2 m).symm.trans ((counts 2 u).symm.trans (Sweep.two_iff.mpr h))))
  have all : Three (source u) := by
    obtain ⟨_,_,w,d,h,r,nw⟩ := triple
    obtain ⟨p,nf⟩ := path sc (w := w) ⟨_,d,_,h,_,r,rfl⟩ nw
    exact Sweep.three_iff.mp (Sweep.normal_iff.mpr ⟨_,p,nf⟩)
  exact ⟨operand u,⟨width sc,(active u).1,(active u).2,⟨a3,need⟩,all⟩,
    fun typ => bad ((closing n m).2.2.2 (extract typ))⟩

theorem closed_iff : (∀ m, Three m → F1.Typable m) ↔
    ∀ a, Target a → F1.Typable (.app Term.selfApp a) := by
  constructor
  · exact fun h _ ok => h _ ok.2.2.2.2
  · intro test m path
    apply Classical.byContradiction
    intro bad
    obtain ⟨a,ok,miss⟩ := reduces path bad
    exact miss (test a ok)

/-- Q212 and Q186 are equivalent. -/
theorem unfinished_iff : (∀ m, Three m → F1.Typable m) ↔
    ∀ a, 0 < redexes a → Three (.app Term.selfApp a) → F1.Typable (.app Term.selfApp a) := by
  constructor
  · exact fun h _ _ p => h _ p
  · intro self
    apply closed_iff.mpr
    intro a ok
    obtain ⟨_,_,_,⟨_,need⟩,h⟩ := ok
    exact self a (Nat.pos_of_ne_zero fun nf => need ⟨_,_,.refl a,.refl a,nf⟩) h

end FrontierResearch.Lowering.LiveEmbed
