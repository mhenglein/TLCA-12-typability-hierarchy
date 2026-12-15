import TLCA12.ParameterMass

/-! Powers of a substitution as literal syntax. The stopping
condition here is equality before normalization. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def after (t : KSub V V) (m : Nat) : KSub V V :=
  fun ⦃_⦄ x => iterate t m (.var x)

def Stops (t : KSub V V) (m : Nat) := after t (m+1) = after t m

def Cheap (t : KSub V V) (c : Nat) := ∀ ⦃i⦄ (x : KVar V i), size (t x) ≤ c

theorem sub_after (z : Con V i) (t : KSub V V) (m : Nat) :
    z.sub (after t m) = iterate t m z := by
  have v := Raw.iter_sub z KSub.identity t m
  rw [Con.sub_id] at v
  exact v.symm

theorem after_zero (t : KSub V V) : after t 0 = KSub.identity := rfl

theorem after_succ (t : KSub V V) (m : Nat) (x : KVar V i) :
    after t (m+1) x = (t x).sub (after t m) := by
  rw [sub_after]
  change iterate t (m+1) (.var x) = iterate t m (iterate t 1 (Con.var x))
  rw [iter_add,Nat.add_comm 1]

theorem Stops.later {s : KSub V V} (l : Stops s n) (d : n ≤ m) :
    after s m = after s n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le d
  clear d
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [← Nat.add_assoc]
    unfold Stops at l
    funext i x
    rw [after_succ,ih,← after_succ,l]

theorem after_id (V : List Kind) (n : Nat) :
    after (KSub.identity : KSub V V) n = KSub.identity := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i x
    rw [after_succ,ih,Con.sub_id]

end TLCA12.Offset.Pattern.Parameter.Motion
