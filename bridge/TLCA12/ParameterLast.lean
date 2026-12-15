import TLCA12.ParameterPooling

/-! A pointwise arrow in the final argument of a register. Earlier
arguments can be fixed before or after making the arrow. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

theorem branch_test {f g : Con V (Reg (n+1))}
    (e : Test _ f g) : Test _ (branchAt f) (branchAt g) :=
  testApply (i := Flag) (j := Reg n) (testWeaken (j := Reg (n+1)) e Flag) (.var .top)

theorem branch_ok {f : Con V (Reg (n+1))} (o : f.Fits 2) : (branchAt f).Fits 2 :=
  ⟨o.ren _,show Flag.order ≤ 2 by decide⟩

theorem branch_size (f : Con V (Reg (n+1))) : size (branchAt f) = size f + 2 :=
  congrArg (· + 2) (size_ren f (KRen.wk (j := Flag)))

def last : (n : Nat) → {V : List Kind} → Con V (Reg (n+1)) → Con V (Reg n)
  | 0, _, f => .arr (part f false) (part f true)
  | n+1, _, f => .lam (last n (branchAt f))

theorem last_sub (f : Con V (Reg (n+1))) (s : KSub V W) :
    (last n f).sub s = last n (f.sub s) := by
  induction n generalizing V W with
  | zero => rfl
  | succ n ih => exact congrArg Con.lam ((ih (branchAt f) (s.lift Flag)).trans
      (congrArg (last n) (Reuse.branch_sub f s)))

theorem last_part (f : Con V (Reg (n+1+1))) (d : Bool) :
    (part (last (n+1) f) d).Conv (last n (part f d)) := by
  apply Con.Conv.trans (.beta _ _)
  unfold Con.openAt
  rw [last_sub]
  have e : (branchAt f).sub (KSub.first (bit V d)) = part f d := by
    exact congrArg (fun g : Con V (Reg (n+1+1)) => g.ap (bit V d)) (cancel f (bit V d))
  rw [e]
  exact .refl _

theorem last_test {f g : Con V (Reg (n+1))} (e : Test _ f g) :
    Test _ (last n f) (last n g) := by
  induction n generalizing V with
  | zero =>
    exact Con.Conv.arr (testApply e (bit V false)) (testApply e (bit V true))
  | succ n ih => exact abstractTest (ih (branch_test e))

theorem last_ok {f : Con V (Reg (n+1))} (o : f.Fits 2) : (last n f).Fits 2 := by
  induction n generalizing V with
  | zero => exact ⟨part_ok o (by decide) _,part_ok o (by decide) _⟩
  | succ n ih => exact ⟨bank_low (n+1) (Nat.zero_le _),ih (branch_ok o)⟩

theorem last_size (f : Con V (Reg (n+1))) : size (last n f) = 2*size f + 10*n + 13 := by
  induction n generalizing V with
  | zero => change size (part f false) + size (part f true) + 1 = _
            rw [part_size,part_size];omega
  | succ n ih =>
    change 5 + size (last n (branchAt f)) + 1 = _
    rw [ih,branch_size]
    omega

end TLCA12.Offset.Pattern.Parameter.Motion
