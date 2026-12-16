import TLCA12.ParameterBins

/-! Leaves refer to typed variables of precisely the residual arity.
An empty subtree has one closed default, at any arity. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

inductive Prefix (K : List Kind) : Nat → Type where
  | vacant (a : Nat) : Prefix K a
  | leaf {a : Nat} (x : KVar K (Reg a)) : Prefix K a
  | join {a : Nat} (l r : Prefix K a) : Prefix K (a+1)

namespace Prefix

def list : {n : Nat} → Prefix K n → Items K
  | _, .vacant _ => []
  | _, .leaf x => [⟨_,x⟩]
  | _, .join l r => l.list ++ r.list

def forks : {n : Nat} → Prefix K n → Nat
  | _, .vacant _ => 0
  | _, .leaf _ => 0
  | _, .join l r => l.forks + r.forks + 1

theorem capacity (D : Prefix K n) : weight D.list ≤ 2^n := by
  induction D with
  | vacant => exact Nat.zero_le _
  | @leaf a x =>
    change 2^args (Reg a) + 0 ≤ _
    rw [args_reg,Nat.add_zero]
    exact Nat.le_refl _
  | join l r u v =>
    rw [list,weight_append,Nat.pow_succ];omega

theorem singleton {x : Slot K} (u : x.1 = Reg (height x)) (v : height x = n) :
    ∃ D : Prefix K n, [x].Perm D.list ∧ D.forks ≤ n * [x].length := by
  rw [v] at u
  obtain ⟨k,x⟩ := x
  change k = Reg n at u
  subst k
  exact ⟨.leaf x,.refl _,Nat.zero_le _⟩

theorem represent (xs : Items K) (u : ∀ x ∈ xs, x.1 = Reg (height x))
    (w : weight xs ≤ 2^n) :
    ∃ D : Prefix K n, xs.Perm D.list ∧ D.forks ≤ n * xs.length := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨.vacant _,.refl _,Nat.zero_le _⟩
    | cons x xs =>
      cases xs with
      | nil =>
        apply singleton (u _ List.mem_cons_self)
        exact Nat.eq_zero_of_le_zero (Reuse.exponents
          (Nat.le_trans (each_le List.mem_cons_self) w))
      | cons y ys =>
        have e := each_lt (x := x) (xs := x::y::ys) List.mem_cons_self
          (by simp)
        have : 0 < 2^height x := Nat.pow_pos (by decide)
        rw [Nat.pow_zero] at w;omega
  | succ n ih =>
    by_cases z : xs = []
    · subst xs
      exact ⟨.vacant _,.refl _,Nat.zero_le _⟩
    by_cases f : ∃ x ∈ xs, height x = n+1
    · obtain ⟨x,h,e⟩ := f
      have g : xs.length < 2 := by
        apply Nat.lt_of_not_le
        intro l
        have a := each_lt h l
        rw [e] at a;omega
      cases xs with
      | nil => contradiction
      | cons y ys =>
        obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero (by
          rw [List.length_cons] at g;omega)
        obtain rfl := List.mem_singleton.mp h
        exact singleton (u _ List.mem_cons_self) e
    have b : ∀ x ∈ xs, height x ≤ n := by
      intro x h
      have c := Reuse.exponents (Nat.le_trans (each_le h) w)
      have : height x ≠ n+1 := fun e => f ⟨x,h,e⟩
      omega
    rw [Nat.pow_succ] at w
    obtain ⟨ls,rs,p,v,y⟩ := bins (Nat.le_refl _) b (by omega)
    obtain ⟨l,g,i⟩ := ih ls (fun x h => u x (p.symm.subset (List.mem_append_left _ h))) v
    obtain ⟨r,h,j⟩ := ih rs (fun x m => u x (p.symm.subset (List.mem_append_right _ m))) y
    refine ⟨.join l r,p.trans (g.append h),?_⟩
    have pos := List.length_pos_iff.mpr z
    have e := p.length_eq
    rw [List.length_append] at e
    rw [forks,Nat.succ_mul,e,Nat.mul_add]
    omega

theorem exact_capacity (xs : Items K) (u : ∀ x ∈ xs, x.1 = Reg (height x)) :
    (∃ D : Prefix K n, xs.Perm D.list) ↔ weight xs ≤ 2^n := by
  constructor
  · rintro ⟨D,p⟩
    rw [weight_perm p];exact D.capacity
  · intro w
    obtain ⟨D,p,_⟩ := represent xs u w
    exact ⟨D,p⟩

end Prefix

end TLCA12.Offset.Pattern.Parameter.Packing
