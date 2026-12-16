import TLCA12.ParameterUnroll

/-! Bind a whole block of selector arguments around the rest of
the computation. We need conversion only after opening the binders. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def Builds (q h b : Nat) :=
  ∀ ⦃V⦄ (a : Con V (Reg q)), a.Fits 3 → uses a = 0 →
    ∃ x : Ty V, x.Fits 3 ∧ uses x ≤ h ∧ x.Conv (tree q a) ∧
      ∀ ⦃W⦄ (r : KSub V W), size (x.sub r) ≤ (size (a.sub r) + 20*q + 4*h + 1) * 2^b

theorem base (l : q ≤ b) : Builds q 0 b := by
  intro V a e z
  refine ⟨spread q a,spread_ok e,Nat.le_of_eq (spread_zero z),spread_tree a,?_⟩
  intro W r
  rw [spread_sub]
  have w := spread_size (a.sub r)
  apply Nat.le_trans (Nat.le_add_right _ 1)
  rw [w]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) l)

theorem branch_sub (a : Con V (Reg (n+1))) (r : KSub V W) :
    (branchAt a).sub (r.lift Flag) = branchAt (a.sub r) :=
  congrArg (fun g : Con (Flag :: W) (Reg (n+1)) => g.ap (.var .top))
    (Con.sub_wk a r Flag)

theorem opened {a : Con V (Reg (n+1))} {x : Con (Flag :: V) (Reg p)}
    (w : (spread p x).Conv (tree n (branchAt a))) (u : Bool) :
    (spread p (part (.lam x) u)).Conv (tree n (part a u)) := by
  have z := w.sub (KSub.first (bit V u))
  rw [spread_sub,tree_sub] at z
  have e : (branchAt a).sub (KSub.first (bit V u)) = part a u :=
    congrArg (fun g : Con V (Reg (n+1)) => g.ap (bit V u)) (cancel a (bit V u))
  rw [e] at z
  exact (spread_conv (Con.Conv.beta x (bit V u))).trans z

theorem reg_ok_bound (p : Nat) : (Reg p).order ≤ 3 :=
  Nat.le_trans (reg_ok p) (by decide)

theorem prepare (w : Builds q h b) (p : Nat) (a : Con V (Reg (q+p)))
    (e : a.Fits 3) (z : uses a = 0) :
    ∃ x : Con V (Reg p), x.Fits 3 ∧ uses x ≤ h ∧ (spread p x).Conv (tree (q+p) a) ∧
      ∀ ⦃W⦄ (r : KSub V W), size (x.sub r) ≤
        (size (a.sub r) + 20*q + 4*h + 1 + 2*p) * 2^b + 6*p := by
  induction p generalizing V with
  | zero => exact w a e z
  | succ p ih =>
    have y : uses (branchAt a) = 0 := by
      change uses (a.ren (KRen.wk (j := Flag))) = 0
      rw [uses_ren,z]
    obtain ⟨x,f,u,c,l⟩ := ih (branchAt a) ⟨e.ren _,show Flag.order ≤ 3 by decide⟩ y
    refine ⟨.lam x,⟨reg_ok_bound (p+1),f⟩,u,.trans (.arr (opened c false)
      (opened c true)) (tree_split a).symm,?_⟩
    intro W r
    have d := l (r.lift Flag)
    rw [branch_sub] at d
    have v : size (branchAt (a.sub r)) = size (a.sub r) + 2 :=
      congrArg (· + 2) (size_ren (a.sub r) (KRen.wk (j := Flag)))
    rw [v] at d
    change 5 + size (x.sub (r.lift Flag)) + 1 ≤ _
    have j : size (a.sub r) + 20*q + 4*h + 1 + 2*(p+1) =
        size (a.sub r) + 2 + 20*q + 4*h + 1 + 2*p := by omega
    rw [j]
    omega

end TLCA12.Offset.Pattern.Parameter.Reuse
