import TLCA12.RayTestCore

/-! An application cancels one unit of a sending weight. Leading
binders add the receiving weight. Keep the chosen input at the head. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

def spine : Nat → Con [.star] .star
  | 0 => .var .top
  | k+1 => .arr (Fan.name _) (spine k)

theorem fits (n i : Nat) : (spine n).Fits i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ _ ih => exact ⟨Fan.good _ _,ih⟩

def use : Nat → Nat → Tm
  | 0,i => .var i
  | a+1,i => .ap (use a i) Network.identity

def test : Nat → Nat → Nat → Tm
  | 0,a,i => use a i
  | b+1,a,i => .lam (test b a (i+1))

theorem normal (b a i : Nat) : (test b a i).Normal := by
  induction b generalizing i with
  | succ b ih => exact ih (i+1)
  | zero =>
    change (use a i).Normal
    induction a with
    | zero => trivial
    | succ k ih =>
      refine ⟨ih,trivial,?_⟩
      intro t
      cases k <;> simp [use]

theorem head (b a i : Nat) : MinBound.Left i b a (test b a i) := by
  induction b generalizing i with
  | succ b ih => exact .lam (ih (i+1))
  | zero =>
    change MinBound.Left i 0 a (use a i)
    induction a with
    | zero => exact .here
    | succ _ ih => exact .ap ih

theorem ident {K} (r : Nat) (Γ : OCtx K) :
    Ranked r Γ Network.identity (Fan.name K) :=
  .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)

theorem typed {Γ : OCtx [.star]} {a k : Nat} (b r : Nat)
    (h : Ranked r Γ (.var i) (spine (k+a))) :
    Ranked r Γ (test b a i) (spine (k+b)) := by
  induction b generalizing Γ i with
  | succ b ih => exact .lam (ih (i := i+1) (h.rename Nat.succ (fun _ _ p => p))) (Fan.good _ _)
  | zero =>
    change Ranked r Γ (use a i) (spine k)
    induction a generalizing k with
    | zero => exact h
    | succ a ih =>
      have eq : k+(a+1) = (k+1)+a := by omega
      rw [eq] at h
      exact .ap (ih h) (ident _ _)

end TLCA12.Offset.RayTest
