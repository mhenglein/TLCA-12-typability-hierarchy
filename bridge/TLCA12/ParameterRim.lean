import TLCA12.ParameterEnds

/-! The outside edge of a register. The side d keeps taking d
and recording the other child. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def rim (d : Bool) : (a : Nat) → Col V a → (Row a).Val V
  | 0, f => f
  | a+1, f => (part f (!d),rim d a (part f d))

theorem rim_sub (d : Bool) (f : Col V a) (s : KSub V W) :
    (Row a).sub (rim d a f) s = rim d a (f.sub s) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    exact pair_eq (part_sub f (!d) s)
      ((ih (part f d)).trans (congrArg (rim d a) (part_sub f d s)))

theorem rim_near (d : Bool) {f g : Col V a} (l : Test _ f g) :
    (Row a).near (rim d a f) (rim d a g) := by
  induction a with
  | zero => exact l
  | succ n ih => exact ⟨testApply (i := Flag) (j := Reg n) l (bit V (!d)),
      ih (testApply (i := Flag) (j := Reg n) l (bit V d))⟩

theorem rim_last (d : Bool) (f : Col V (a+1)) :
    (Row a).near (rim d a (last a f)) (peel d a (rim d (a+1) f)) := by
  induction a with
  | zero => cases d <;> exact Con.Conv.refl _
  | succ n ih =>
    exact ⟨fromConv (last_part f (!d)),Bundle.trans
      (rim_near d (fromConv (last_part f d))) (ih (part f d))⟩

def view (a j : Nat) (c d : Bool) (z : (Live a j).Val V) : (Row a).Val V :=
  if d = c then
    finish (X := rest j) (Y := Ground) (comb c j) a z.2
  else rim d a z.1

theorem view_sub (c d : Bool) (z : (Live a n).Val V) (s : KSub V W) :
    (Row a).sub (view a n c d z) s = view a n c d ((Live a n).sub z s) := by
  unfold view
  split
  · exact finish_sub (X := rest n) (Y := Ground) (e := comb c n) (f := comb c n)
      s (fun x => comb_sub c n x s) a z.2
  · exact rim_sub _ _ _

theorem view_near (c d : Bool) {z w : (Live a n).Val V} (l : (Live a n).near z w) :
    (Row a).near (view a n c d z) (view a n c d w) := by
  unfold view
  split
  · exact finish_near (X := rest n) (Y := Ground) (e := comb c n)
      (fun ⦃_ _⦄ x => comb_near c x) l.2
  · exact rim_near _ l.1

end TLCA12.Offset.Pattern.Parameter.Motion
