import TLCA12.ParameterUnshared

/-! Ordinary binary selectors. The local operations bind only proper
variables. They behave as Boolean gates on actual bits. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

def sumBit (c b : Con V Flag) : Con V Flag :=
  lam2 (app2 (wk2 .star c)
    (app2 (wk2 .star b) fst (.var .top))
    (app2 (wk2 .star b) (.var .top) fst))

def nextBit (c b : Con V Flag) : Con V Flag :=
  lam2 (app2 (wk2 .star c) fst (app2 (wk2 .star b) fst (.var .top)))

theorem sum_sub (c b : Con V Flag) (s : KSub V W) :
    (sumBit c b).sub s = sumBit (c.sub s) (b.sub s) := by
  simp only [sumBit,lam2,app2,wk2,fst,Con.sub,Con.sub_wk,KSub.lift]
  rfl

theorem next_sub (c b : Con V Flag) (s : KSub V W) :
    (nextBit c b).sub s = nextBit (c.sub s) (b.sub s) := by
  simp only [nextBit,lam2,app2,wk2,fst,Con.sub,Con.sub_wk,KSub.lift]
  rfl

theorem sum_ok {c b : Con V Flag} (u : c.Fits 2) (v : b.Fits 2) :
    (sumBit c b).Fits 2 := by
  have x : (fst (V := V) (i := .star)).Fits 2 := Nat.zero_le _
  have y : (Con.var (KVar.top (V := .star :: V) (k := .star))).Fits 2 := Nat.zero_le _
  exact lam2_ok (by decide) ⟨⟨(u.ren _).ren _,⟨⟨(v.ren _).ren _,x⟩,y⟩⟩,⟨⟨(v.ren _).ren _,y⟩,x⟩⟩

theorem next_ok {c b : Con V Flag} (u : c.Fits 2) (v : b.Fits 2) :
    (nextBit c b).Fits 2 := by
  have x : (fst (V := V) (i := .star)).Fits 2 := Nat.zero_le _
  have y : (Con.var (KVar.top (V := .star :: V) (k := .star))).Fits 2 := Nat.zero_le _
  exact lam2_ok (by decide) ⟨⟨(u.ren _).ren _,x⟩,⟨⟨(v.ren _).ren _,x⟩,y⟩⟩

theorem bit_case (b : Bool) (x y : Ty V) : (app2 (bit V b) x y).Conv (if b then y else x) := by
  cases b
  · exact fstC _ _
  · exact sndC _ _

theorem sum_value (c b : Bool) :
    (sumBit (bit V c) (bit V b)).Conv (bit V (c ^^ b)) := by
  have a (z : Bool) : wk2 .star (bit V z) = bit _ z := by cases z <;> rfl
  unfold sumBit
  rw [a,a]
  cases c <;> cases b <;> apply Con.Conv.lam <;> apply Con.Conv.lam <;>
    apply Con.Conv.trans (bit_case _ _ _)
  · exact fstC _ _
  · exact sndC _ _
  · exact fstC _ _
  · exact sndC _ _

theorem next_value (c b : Bool) :
    (nextBit (bit V c) (bit V b)).Conv (bit V (c && b)) := by
  have a (z : Bool) : wk2 .star (bit V z) = bit _ z := by cases z <;> rfl
  unfold nextBit
  rw [a,a]
  cases c <;> cases b <;> apply Con.Conv.lam <;> apply Con.Conv.lam <;>
    apply Con.Conv.trans (bit_case _ _ _)
  · exact .refl _
  · exact .refl _
  · exact fstC _ _
  · exact sndC _ _

end TLCA12.Offset.Pattern.Parameter.Linear
