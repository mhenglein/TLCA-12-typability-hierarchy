import FrontierResearch.Lowering.SelfFlat
import FrontierResearch.Lowering.SelfFixed
import FrontierResearch.Lowering.SelfMixed
import FrontierResearch.Lowering.NestSufficient

/-! One declaration accepts itself as well as every external input
at each tested positive depth. The literal self-call also supplies a
non-erasing outer contraction even with no external inputs. -/
namespace FrontierResearch.Lowering.SelfClient
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec (Pair Iterates iterate endomorphism)
open NestPath (Ends)
open NestDepth (Neutral Uniform)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

open SelfSpec (Solved Repeats)
open CriticalPositiveCall (declaration)
open NestSpec (chain)

/-- Use only one copy of the supplied operator. The additional
argument is literally d d under the same binder. -/
def body (xs : List (Nat × Term)) :=
  Term.app (NestPath.body xs) (.app (.var 0) (.var 0))

def program (b : Term) (xs : List (Nat × Term)) :=
  Term.app (.lam (body xs)) (.lam b)

def Eligible (b : Term) := ∃ w, Develop (inst b (.lam b)) w ∧ redexes w = 0

/-- For U itself, the necessary occurrence restrictions are also
sufficient. For U = I the sole substitution returns I unchanged. -/
theorem eligible_iff (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Eligible b ↔ Limits (.lam b) 0 b := by
  constructor
  · exact fun h => BatchShape.limits nf ⟨nf,h⟩
  intro lim
  by_cases id : b = .var 0
  · subst b
    exact ⟨Term.identity,.refl _,rfl⟩
  · exact (NestSufficient.sufficient nf nf used id lim).2

def UniformSelf (b : Term) :=
  ∃ p, Repeats p ∧ ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
    (∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) →
    F1.HasType [] (context (n+1)) (.lam b) p ∧
    F1.HasType [] (p :: context (n+1)) (body xs) bottom ∧
    F1.HasType [] (context (n+1)) (program b xs) bottom ∧
    ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0

private def Handles (b : Term) :=
  ∃ p, F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧ Repeats p ∧
    ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
      (∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) →
      F1.HasType [] (p :: context (n+1)) (NestPath.body xs) bottom

private theorem passive (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (quiet : ¬ Active (.lam b)) : Handles b := by
  let p := declaration (.lam b)
  have typed := CriticalPositiveCall.declaration_type (u := .lam b) nf
    (Nat.le_refl (freeWidth (.lam b)))
  refine ⟨p,typed,?_,?_⟩
  · intro g f fn j
    refine iterate (fun z => ∃ t, F1.HasType [] g z t) ⟨p,fn⟩ ?_ j
    rintro z ⟨t,arg⟩
    have ok : redexes (inst b Term.identity) = 0 := Decidable.byContradiction quiet
    unfold p at fn
    rw [declaration,if_pos ok] at fn
    have res := F1.HasType.app (.inst fn (F1.Boundary.typing_is_proper arg)) arg
    exact ⟨⟨_,res⟩,_,res⟩
  · intro xs n _ ok
    have fn : F1.HasType [] (p :: context (n+1)) (.var 0) p :=
      .var rfl (F1.Boundary.typing_is_proper typed)
    have no : calls 0 b = false :=
      Bool.eq_false_iff.mpr (fun yes => quiet ((BatchVisible.active_test nf).mpr yes))
    induction xs with
    | nil => exact .var rfl kb
    | cons a xs ih =>
      obtain ⟨k,m⟩ := a
      obtain ⟨pos,pass,width⟩ := ok (k,m) (by simp)
      have tail := ih (fun a h => ok a (by simp [h]))
      cases k with
      | zero => exact (Nat.lt_irrefl _ pos).elim
      | succ j =>
        have two : NestCore.Ready b m := by
          by_cases big : 2 ≤ j+1
          · exact NestPath.ready used big pass
          · obtain rfl : j = 0 := by omega
            obtain ⟨V,w,first,last,nw⟩ := pass
            obtain ⟨u,step,nu⟩ := NestDepth.one_all nf (.inl no) (V := V) ⟨w,last,nw⟩ 1
            exact ⟨V,u,first,step,nu⟩
        obtain ⟨_,arg⟩ := NestCore.passive used quiet two width fn j
        exact .app (.inst tail (.arr (F1.Boundary.typing_is_proper arg) kb)) arg

private theorem active (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (act : Active (.lam b)) (sol : Solved b) : Handles b := by
  obtain ⟨p,h,accept,one,many⟩ := sol
  exact ⟨p,h,accept,MixSupply.fixed_client nf act used h (fun hv off => one hv off.1)
    (fun pr ne off => many pr ne off.1)⟩

/-- k counts the extra applications beyond the first d d. -/
def nestedBody (xs : List (Nat × Term)) (k : Nat) :=
  Term.app (NestPath.body xs) (chain (.var 0) (k+1) (.var 0))

def nested (b : Term) (xs : List (Nat × Term)) (k : Nat) :=
  Term.app (.lam (nestedBody xs k)) (.lam b)

private theorem expand_self (used : 0 < occurrences 0 b) (k : Nat) :
    Develop (inst (chain (.var 0) k (.var 0)) (.lam b)) (NestPath.expand b k (.lam b)) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .beta (.refl _) ih used

/-- The ordinary path uses the actual expansion at this depth. -/
theorem nested_three (used : 0 < occurrences 0 b)
    (self : NestDepth.Finishes b (.lam b) (k+1)) (ok : ∀ a ∈ xs, Ends b a.1 a.2) :
    ∃ a c w, Develop (nested b xs k) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  obtain ⟨c,w,left,right,nw,ne⟩ := NestPath.rounds used xs ok
  obtain ⟨u,finish,nu⟩ := self
  have useD : 0 < occurrences 0 (nestedBody xs k) := by simp [nestedBody,chain,occurrences]; omega
  exact ⟨_,_,_,.beta (.refl _) (.refl _) useD,.app left (expand_self used (k+1)),
    .app right finish,NestDepth.make_app ne nw nu⟩

theorem three (used : 0 < occurrences 0 b) (self : Eligible b)
    (ok : ∀ a ∈ xs, Ends b a.1 a.2) :
    ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  exact nested_three (k := 0) used self ok

/-- Typing needs only the original self-call test, whatever k is. -/
def UniformNested (b : Term) :=
  ∃ p, Repeats p ∧ ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
    (∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) →
    F1.HasType [] (context (n+1)) (.lam b) p ∧
    ∀ k, F1.HasType [] (p :: context (n+1)) (nestedBody xs k) bottom ∧
      F1.HasType [] (context (n+1)) (nested b xs k) bottom

private theorem deeper (sol : Handles b) : UniformNested b := by
  obtain ⟨p,h,accept,ordinary⟩ := sol
  refine ⟨p,accept,?_⟩
  intro xs n sz ok
  have src := FreeOperand.grow h sz
  have kp := F1.Boundary.typing_is_proper src
  have fn : F1.HasType [] (p :: context (n+1)) (.var 0) p := .var rfl kp
  have prev := ordinary xs n sz ok
  refine ⟨src,?_⟩
  intro k
  obtain ⟨_,arg⟩ := accept fn k
  have typed : F1.HasType [] (p :: context (n+1)) (nestedBody xs k) bottom :=
    .app (.inst prev (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
  exact ⟨typed,.app (.lam kp typed) src⟩

theorem choose_active (nf : redexes b = 0) (hit : Active (.lam b))
    (self : Eligible b) : Solved b := by
  have ready : Ready b (.lam b) := ⟨nf,self⟩
  by_cases both : ∃ v, Ready b v ∧ Returns v ∧ Active v
  · obtain ⟨v,sv,rv,av⟩ := both
    exact SelfFixed.solve nf hit rv av sv
  by_cases ret : ∃ v, Ready b v ∧ Returns v
  · obtain ⟨v,sv,rv⟩ := ret
    exact SelfMixed.solve nf hit ready rv sv (fun z sz rz az => both ⟨z,sz,rz,az⟩)
  · exact SelfFlat.solve nf hit ready (fun z h r => ret ⟨z,h,r⟩)

private theorem choose (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (self : Eligible b) : Handles b := by
  by_cases hit : Active (.lam b)
  case neg => exact passive nf used hit
  exact active nf used hit (choose_active nf hit self)

/-- A single self-test suffices for typing at every positive depth. -/
theorem all_depths (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (self : Eligible b) : UniformNested b := deeper (choose nf used self)

/-- The literal d d client also has a three-round path, even when xs is empty. -/
theorem own_tests (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (self : Eligible b) : UniformSelf b := by
  obtain ⟨p,rep,all⟩ := all_depths nf used self
  refine ⟨p,rep,?_⟩
  intro xs n sz ok
  obtain ⟨h,calls⟩ := all xs n sz ok
  exact ⟨h,(calls 0).1,(calls 0).2,three used self (fun a ha => (ok a ha).2.1)⟩

end FrontierResearch.Lowering.SelfClient
