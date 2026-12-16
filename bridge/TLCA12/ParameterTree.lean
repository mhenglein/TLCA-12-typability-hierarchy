import TLCA12.ParameterCarry

/-! Exploit one order-three redex at each level. The code has
one occurrence of its argument. Its conversion exposes both subtrees. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

def branchAt (f : Con V (Reg (n+1))) : Con (Flag :: V) (Reg n) :=
  (f.ren KRen.wk).ap (.var .top)

def duplicate (V : List Kind) : Con V (.arr (Reg 1) .star) :=
  .lam (.arr (part (.var .top) false) (part (.var .top) true))

def tree : (n : Nat) → {V : List Kind} → Con V (Reg n) → Ty V
  | 0, _, f => f
  | n+1, V, f => (duplicate V).ap (.lam (tree n (branchAt f)))

theorem tree_ok {f : Con V (Reg n)} (h : f.Fits 3) : (tree n f).Fits 3 := by
  induction n generalizing V with
  | zero => exact h
  | succ n ih =>
    have q : (Con.var (KVar.top (V := V) (k := Reg 1))).Fits 3 :=
      show (Reg 1).order ≤ 3 by decide
    exact ⟨⟨by decide,part_ok (n := 0) q (by decide) _,part_ok (n := 0) q (by decide) _⟩,
      by decide,ih (f := branchAt f) ⟨h.ren _,show Flag.order ≤ 3 by decide⟩⟩

theorem tree_sub (f : Con V (Reg n)) (s : KSub V W) :
    (tree n f).sub s = tree n (f.sub s) := by
  induction n generalizing V W with
  | zero => rfl
  | succ n ih =>
    have e : (branchAt f).sub (s.lift Flag) = branchAt (f.sub s) := by
      exact congrArg (fun g : Con (Flag :: W) (Reg (n+1)) => g.ap (.var .top))
        (Con.sub_wk f s Flag)
    exact congrArg (fun a => (duplicate W).ap (.lam a))
      ((ih (branchAt f) (s.lift Flag)).trans (congrArg (tree n) e))

theorem tree_open (f : Con V (Reg (n+1))) (b : Bool) :
    ((Con.lam (tree n (branchAt f))).ap (bit V b)).Conv (tree n (part f b)) := by
  apply Con.Conv.trans (.beta _ _)
  unfold Con.openAt
  rw [tree_sub]
  have h : (branchAt f).sub (KSub.first (bit V b)) = part f b := by
    exact congrArg (fun g : Con V (Reg (n+1)) => g.ap (bit V b)) (cancel f (bit V b))
  rw [h]
  exact .refl _

theorem tree_split (f : Con V (Reg (n+1))) :
    (tree (n+1) f).Conv (.arr (tree n (part f false)) (tree n (part f true))) := by
  apply Con.Conv.trans (.beta _ _)
  exact .arr (tree_open f false) (tree_open f true)

theorem tree_test {f g : Con V (Reg n)} (h : Test (Reg n) f g) :
    (tree n f).Conv (tree n g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have p (b : Bool) := ih (f := part f b) (g := part g b) (testApply h (bit V b))
    exact (tree_split f).trans ((Con.Conv.arr (p false) (p true)).trans (tree_split g).symm)

end TLCA12.Offset.Pattern.Parameter.Compact
