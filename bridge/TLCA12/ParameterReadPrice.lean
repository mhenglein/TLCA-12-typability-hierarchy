import TLCA12.ParameterRowPrice

/-! A reading either attaches a comb of proper entries or follows
an edge of a single register. Both operations have controlled price. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {c : Nat}

def reading (h c : Nat) := (h+2)*(c+1) + 6*h

theorem reading_ge (h c : Nat) : c ≤ reading h c := by
  unfold reading
  rw [Nat.add_mul]
  omega

theorem comb_cost (d : Bool) {z : (rest n).Val V} (o : (rest n).fits h c z) :
    (comb d n z).Fits 2 ∧ size (comb d n z) ≤ (n+2)*(c+1) := by
  induction n with
  | zero =>
    have t : size z ≤ c := o.2.2
    cases d
    · exact ⟨o.2.1,by change size z ≤ _;omega⟩
    · exact ⟨⟨o.2.1,o.2.1⟩,by change size z + size z + 1 ≤ _;omega⟩
  | succ n ih =>
    obtain ⟨p,l⟩ := ih o.2
    have t : size z.1 ≤ c := o.1.2.2
    refine ⟨fork_ok d o.1.2.1 p,?_⟩
    apply Nat.le_trans (Nat.le_of_eq (fork_size d z.1 (comb d n z.2)))
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add t l) 1)
    rw [show n+1+2 = n+2+1 by omega,Nat.succ_mul (n+2)];omega

theorem rim_price (d : Bool) {f : Col V n} (l : n ≤ h) (o : f.Fits 2) :
    (Row n).fits h (size f + 6*n) (rim d n f) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,o,Nat.le_refl _⟩
  | succ n ih =>
    refine ⟨⟨by omega,part_ok o (by decide) _,?_⟩,?_⟩
    · change size (part f (!d)) ≤ _
      rw [part_size];omega
    · exact Bundle.raise (ih (by omega) (part_ok o (by decide) d)) (by rw [part_size];omega)

theorem view_price (d e : Bool) (l : n ≤ h) {z : (Live a n).Val V} (o : (Live a n).fits h c z) :
    (Row a).fits h (reading h c) (view a n d e z) := by
  rw [view]
  split
  · apply finish_price (reading_ge _ _) _ o.2
    intro x u
    obtain ⟨k,b⟩ := comb_cost d u
    exact ⟨Nat.zero_le _,k,Nat.le_trans (Nat.le_trans b
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right l 2))) (Nat.le_add_right _ _)⟩
  · have m : a ≤ h := o.1.1
    have b : size z.1 ≤ c := o.1.2.2
    have v : c ≤ (h+2)*(c+1) := by rw [Nat.add_mul];omega
    exact Bundle.raise (rim_price e m o.1.2.1) (by unfold reading;omega)

end TLCA12.Offset.Pattern.Parameter.Motion
