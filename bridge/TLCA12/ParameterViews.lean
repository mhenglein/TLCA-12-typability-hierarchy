import TLCA12.ParameterRim

/-! A whole row before or after one layer is removed. The identity
in view_delay is the reason that phase change and time can commute. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

theorem along (c : Bool) (a j : Nat) (z : (strip (rest j) (a+1)).Val V) :
    finish (X := rest (j+1)) (Y := Ground) (comb c (j+1)) a
      (drop (X := rest j) (Y := rest (j+1)) (fun f y => (f,y)) a z) =
    peel c a (finish (X := rest j) (Y := Ground) (comb c j) (a+1) z) := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (fun v => (last a z.1,v)) (ih z.2)

theorem view_delay (c d : Bool) (a j : Nat) (z : (Live (a+1) j).Val V) :
    (Row a).near (view a (j+1) c d (delay a j z))
      (peel d a (view (a+1) j c d z)) := by
  unfold view
  split
  · rename_i e
    subst d
    change (Row a).near (finish _ _ (drop _ a z.2)) _
    rw [along]
    exact Bundle.refl _ _
  · exact rim_last d z.1

def initial : (a : Nat) → Col V (a+1) → (Live a 0).Val V
  | 0, f => (part f true,part f false)
  | a+1, f => (part f true,initial a (part f false))

theorem initial_sub (f : Col V (a+1)) (s : KSub V W) :
    (Live a 0).sub (initial a f) s = initial a (f.sub s) := by
  induction a with
  | zero => exact pair_eq (part_sub f _ s) (part_sub f _ s)
  | succ a ih =>
    exact pair_eq (part_sub f true s)
      ((ih (part f false)).trans (congrArg (initial a) (part_sub f false s)))

theorem initial_left (n : Nat) (f : Col V n) :
    finish (X := Ground) (Y := Ground) (comb false 0) n (rim false n f) =
      rim false n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => (part f true,x)) (ih _)

theorem initial_rim (n : Nat) (f : Col V (n+1)) :
    initial n f = rim false (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => (part f true,x)) (ih _)

theorem initial_view (n : Nat) (f : Col V (n+1)) (d : Bool) :
    view n 0 false d (initial n f) = rim d n (part f d) := by
  rw [initial_rim]
  cases d
  · exact initial_left _ _
  · rfl

end TLCA12.Offset.Pattern.Parameter.Motion
