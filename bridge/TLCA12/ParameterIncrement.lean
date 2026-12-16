import TLCA12.ParameterDigits

/-! Pass the updated address down the recursion. A local binder
holds the next carry, so writing it does not copy its computation. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

def digit (f : Con V (Reg (n+1))) (c b : Con V Flag) : Con V (Reg n) :=
  f.ap (sumBit c b)

def advance : (n : Nat) → {V : List Kind} → Con V (Reg n) → Con V Flag → Con V (Reg n)
  | 0, _, f, c => app2 c f (.arr f f)
  | n+1, _, f, c => .lam ((Con.lam
      (advance n ((digit (f.ren KRen.wk) (c.ren KRen.wk) (.var .top)).ren KRen.wk) (.var .top))).ap
      (nextBit (c.ren KRen.wk) (.var .top)))

theorem advance_ok {f : Con V (Reg n)} {c : Con V Flag}
    (p : f.Fits 2) (z : c.Fits 2) : (advance n f c).Fits 2 := by
  induction n generalizing V with
  | zero => exact ⟨⟨z,p⟩,p,p⟩
  | succ n ih =>
    have a (W : List Kind) : (Con.var (KVar.top (V := W) (k := Flag))).Fits 2 :=
      show Flag.order ≤ 2 by decide
    have b := bank_low (n+1) (j := .star) (Nat.zero_le _)
    have w : (digit (f.ren KRen.wk) (c.ren KRen.wk) (.var .top)).Fits 2 :=
      ⟨p.ren _,sum_ok (z.ren _) (a V)⟩
    exact ⟨b,⟨b,ih (w.ren _) (a _)⟩,next_ok (z.ren _) (a V)⟩

theorem digit_sub (f : Con V (Reg (n+1))) (c b : Con V Flag) (s : KSub V W) :
    (digit f c b).sub s = digit (f.sub s) (c.sub s) (b.sub s) := by
  exact congrArg (f.sub s).ap (sum_sub c b s)

theorem advance_sub (f : Con V (Reg n)) (c : Con V Flag) (s : KSub V W) :
    (advance n f c).sub s = advance n (f.sub s) (c.sub s) := by
  induction n generalizing V W with
  | zero => rfl
  | succ n ih =>
    simp only [advance,Con.sub,ih,Con.sub_wk,digit_sub,next_sub,KSub.lift]
    rfl

theorem digit_conv {f g : Con V (Reg (n+1))} {c d b : Con V Flag}
    (h : f.Conv g) (e : c.Conv d) : (digit f c b).Conv (digit g d b) :=
  .ap h (.lam (.lam (.ap (.ap ((e.ren _).ren _) (.refl _)) (.refl _))))

theorem advance_conv {f g : Con V (Reg n)} {c d : Con V Flag} (h : f.Conv g) (e : c.Conv d) :
    (advance n f c).Conv (advance n g d) := by
  induction n generalizing V with
  | zero => exact .ap (.ap e h) (.arr h h)
  | succ n ih =>
    rw [advance,advance]
    refine .lam (.ap (.lam (ih ((digit_conv (h.ren _) (e.ren _)).ren _) (.refl _))) ?_)
    exact .lam (.lam (.ap (.ap (((e.ren _).ren _).ren _) (.refl _)) (.refl _)))

theorem digit_beta (f : Con V (Reg (n+1))) (c b : Con V Flag) :
    ((advance (n+1) f c).ap b).Conv (advance n (digit f c b) (nextBit c b)) := by
  rw [advance]
  apply Con.Conv.trans (.beta _ _)
  simp only [Con.openAt,Con.sub,advance_sub,Con.sub_wk,digit_sub,next_sub,KSub.lift,
    KSub.first,cancel]
  apply Con.Conv.trans (.beta _ _)
  simp only [Con.openAt,advance_sub,Con.sub,KSub.first,cancel]
  exact .refl _

theorem advance_part (f : Con V (Reg (n+1))) (c b : Bool) :
    (part (advance (n+1) f (bit V c)) b).Conv
      (advance n (part f (c ^^ b)) (bit V (c && b))) :=
  (digit_beta _ _ _).trans
    (advance_conv (.ap (.refl _) (sum_value c b)) (next_value c b))

end TLCA12.Offset.Pattern.Parameter.Linear
