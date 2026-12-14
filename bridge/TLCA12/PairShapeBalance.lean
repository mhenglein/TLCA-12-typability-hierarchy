import TLCA12.PairShapeCount

/-! A common pair of commuting substitutions can serve every port whose
two counts have the prescribed differences. The common counts need
not agree between different ports. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {K L : List Kind} {s t : KSub K K} {u v : KSub L L}
  {X E V : Type} {r m n : Nat} {A B : Con K .star}

theorem actSteps {A B : Con K .star} (h : Ranked r [A] (.var 0) B)
    (hs : KSub.Fits r s) (k : Nat) : Ranked r [steps s k A] (.var 0) (steps s k B) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih.sub s hs

theorem steps_fit (hs : KSub.Fits r s) (h : A.Fits r) (k : Nat) :
    (steps s k A).Fits r := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih.sub hs

theorem compare {A B U W : Con K .star} (ha : A.Fits r) (hb : B.Fits r)
    (fit : U.Fits r) (h : Ranked r [U] (.var 0) W) (left : A.Conv U) (right : B.Conv W) :
    Ranked r [A] (.var 0) B :=
  changeInput (.conv (.var rfl ha) left fit) (.conv h right.symm hb)

theorem balance (D : Alphabet X) (f : X → Option Bool)
    (hu : KSub.Fits r u) (hv : KSub.Fits r v) (c : Commute u v)
    {a b : List X} (l : count f false a = m + count f false b)
    (q : count f true b = n + count f true a)
    {P Q : Con L .star} (hp : P.Fits r) (hq : Q.Fits r)
    (h : Ranked r [steps u m P] (.var 0) (steps v n Q)) :
    Ranked r [(action D f hu hv c).run a P] (.var 0) ((action D f hu hv c).run b Q) := by
  have g := actSteps (actSteps h hu (count f false b)) hv (count f true a)
  apply compare (Action.fit _ _ hp) (Action.fit _ _ hq)
    (steps_fit hv (steps_fit hu (steps_fit hu hp _) _) _) g
  · have left := run D f hu hv c a P
    rw [l,steps_add] at left
    exact left
  · have right := run D f hu hv c b Q
    rw [q,steps_add] at right
    exact right.trans (steps_conv _ _ (steps_comm c _ _ _).symm)

end TLCA12.Offset.PairShape
