import TLCA12.PairShapeCycle

/-! Assign letters to two commuting counters or ignore them.
The action depends up to conversion only on the two counts. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {K : List Kind} {X : Type} {r : Nat} {s t : KSub K K}

def count (f : X → Option Bool) (b : Bool) : List X → Nat
  | [] => 0
  | x :: w => if f x = some b then count f b w + 1 else count f b w

def pick (s t : KSub K K) : Option Bool → KSub K K
  | none => KSub.identity
  | some false => s
  | some true => t

theorem pickComm (c : Commute s t) (a b : Option Bool) :
    Commute (pick s t a) (pick s t b) := by
  intro A
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> simp only [pick,Con.sub_id]
  all_goals first | exact .refl _ | exact c _ | exact (c _).symm

def action (D : Alphabet X) (f : X → Option Bool)
    (a : KSub.Fits r s) (b : KSub.Fits r t) (c : Commute s t) : Action D r K where
  op x := pick s t (f x)
  fits x := by
    rcases f x with _|(_|_)
    · exact fun ⦃_⦄ _ h => h
    · exact a
    · exact b
  swap _ _ _ := pickComm c _ _

theorem steps_add (s : KSub K K) (m n : Nat) (A : Con K .star) :
    steps s (m+n) A = steps s n (steps s m A) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Con.sub s) ih

theorem steps_conv (s : KSub K K) (n : Nat) {A B : Con K .star} (h : A.Conv B) :
    (steps s n A).Conv (steps s n B) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.sub s

theorem step_comm (c : Commute s t) (m : Nat) (A : Con K .star) :
    (steps s m (A.sub t)).Conv ((steps s m A).sub t) := by
  induction m with
  | zero => exact .refl _
  | succ m ih => exact (ih.sub s).trans (c _).symm

theorem steps_comm (c : Commute s t) (m n : Nat) (A : Con K .star) :
    (steps s m (steps t n A)).Conv (steps t n (steps s m A)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (step_comm c m _).trans (ih.sub t)

theorem run (D : Alphabet X) (f : X → Option Bool)
    (a : KSub.Fits r s) (b : KSub.Fits r t) (c : Commute s t)
    (w : List X) (A : Con K .star) :
    ((action D f a b c).run w A).Conv
      (steps t (count f true w) (steps s (count f false w) A)) := by
  induction w generalizing A with
  | nil => exact .refl _
  | cons x w ih =>
    rw [Action.run]
    refine (ih _).trans ?_
    rcases h : f x with _|(_|_) <;> simp [action,h,count,pick,Con.sub_id]
    · exact .refl _
    · rw [Nat.add_comm _ 1,steps_add s 1]
      exact .refl _
    · rw [Nat.add_comm _ 1,steps_add t 1]
      exact steps_conv t _ (step_comm c _ _)

end TLCA12.Offset.PairShape
