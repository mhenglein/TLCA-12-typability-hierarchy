import TLCA12.ParameterLast

/-! Write every register image with all its outer binders. Testing
the functions then gives actual beta-conversion of the written images. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def sat : (n : Nat) → {V : List Kind} → Con V (Reg n) → Con V (Reg n)
  | 0, _, f => f
  | n+1, _, f => .lam (sat n (branchAt f))

theorem sat_sub (f : Con V (Reg n)) (s : KSub V W) :
    (sat n f).sub s = sat n (f.sub s) := by
  induction n generalizing V W with
  | zero => rfl
  | succ n ih => exact congrArg Con.lam ((ih (branchAt f) (s.lift Flag)).trans
      (congrArg (sat n) (Reuse.branch_sub f s)))

theorem sat_test (f : Con V (Reg n)) : Test _ (sat n f) f := by
  induction n generalizing V with
  | zero => exact Con.Conv.refl _
  | succ n ih =>
    intro W s x
    refine chain (fromConv (.beta _ _)) ?_
    unfold Con.openAt
    rw [sat_sub,Reuse.branch_sub,sat_sub]
    have e : (branchAt (f.sub s)).sub (KSub.first x) = (f.sub s).ap x :=
      congrArg (fun g : Con W (Reg (n+1)) => g.ap x) (cancel _ x)
    rw [e]
    exact ih _

theorem sat_conv {f g : Con V (Reg n)} (e : Test _ f g) :
    (sat n f).Conv (sat n g) := by
  induction n generalizing V with
  | zero => exact e
  | succ n ih => exact .lam (ih (branch_test e))

theorem sat_ok {f : Con V (Reg n)} (o : f.Fits 2) : (sat n f).Fits 2 := by
  induction n generalizing V with
  | zero => exact o
  | succ n ih => exact ⟨bank_low (n+1) (Nat.zero_le _),ih (branch_ok o)⟩

theorem sat_size (f : Con V (Reg n)) : size (sat n f) = size f + 8*n := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    change 5 + size (sat n (branchAt f)) + 1 = _
    rw [ih,branch_size]
    omega

theorem sat_square {s t : KSub V V} {f g : Con V (Reg n)}
    (e : Test _ (f.sub t) (g.sub s)) :
    ((sat n f).sub t).Conv ((sat n g).sub s) := by
  rw [sat_sub,sat_sub]
  exact sat_conv e

end TLCA12.Offset.Pattern.Parameter.Motion
