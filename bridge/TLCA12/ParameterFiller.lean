import TLCA12.ParameterChunk

/-! Replace the compact description of each filling by its blocked
version. The shift is unchanged. No bound is imposed on the proof
other than its order and total written size. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem describe (i : Nat) (l : min n (i-1) ≤ (h+1)*b) (a : Con V (Reg n)) (e : a.Fits 3)
    (z : uses a = 0) :
    ∃ x : Ty V, x.Fits 3 ∧ uses x ≤ h ∧ x.Conv (Compact.fill n a i) ∧
      ∀ ⦃W⦄ (r : KSub V W), size (x.sub r) ≤ (size (a.sub r) + 20*n + 4*h + 1) * 2^b := by
  induction n with
  | zero =>
    refine ⟨a,e,Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _),.refl _,?_⟩
    intro W r
    have t : size (a.sub r) ≤ size (a.sub r) + 20*0 + 4*h + 1 := by omega
    exact Nat.le_trans t (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  | succ n ih =>
    rw [Compact.fill]
    have o (c : Bool) := part_ok e (by decide) c
    have u (c : Bool) : uses (part a c) = 0 := by rw [uses_part,z]
    split
    · have m : n ≤ (h+1)*b := by omega
      obtain ⟨x,y,j,k,d⟩ := blocks m _ (o true) (u true)
      refine ⟨x,y,j,k,?_⟩
      intro W r
      apply Nat.le_trans (d r)
      rw [part_sub,part_size]
      exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨x,y,j,k,d⟩ := ih (by omega) _ (o false) (u false)
      refine ⟨x,y,j,k,?_⟩
      intro W r
      apply Nat.le_trans (d r)
      rw [part_sub,part_size]
      exact Nat.mul_le_mul_right _ (by omega)

theorem congr_read {f g : Nat → Ty V} (c : ∀ i, (f i).Conv (g i)) (a : Form Nat) :
    (a.read f).Conv (a.read g) := by
  induction a with
  | hole i => exact c i
  | arr _ _ u v => exact .arr u v

def plainSize (n b : Nat) := (24*n+2)*2^b
def movedSize (n b : Nat) := (104*n+24)*2^b

def need (b i : Nat) := (i-2)/b

theorem enough (hb : 0 < b) (i : Nat) : i-1 ≤ (need b i+1)*b := by
  unfold need
  have y := Nat.lt_div_mul_add (a := i-2) hb
  rw [Nat.succ_mul]
  omega

theorem needed (hb : 0 < b) (i : Nat) (u : i-1 ≤ (h+1)*b) : need b i ≤ h := by
  apply Nat.le_of_lt_succ
  exact (Nat.div_lt_iff_lt_mul hb).mpr
    (by change i-2 < (h+1)*b;have v : 0 < (h+1)*b := Nat.mul_pos (Nat.succ_pos h) hb;omega)

theorem fillings (hb : 0 < b ∨ n = 0) :
    ∃ f : Nat → Ty (ctx n), (∀ i, (f i).Fits 3) ∧ (∀ i, uses (f i) ≤ need b i) ∧
      (((lhs n).read f).sub (Linear.shift n)).Conv ((rhs n).read f) ∧
      (∀ i, size (f i) ≤ plainSize n b) ∧
      ∀ i, size ((f i).sub (Linear.shift n)) ≤ movedSize n b := by
  have l (i : Nat) : min n (i-1) ≤ (min n (need b i)+1)*b := by
    rcases hb with a|a
    · by_cases e : need b i ≤ n
      · rw [Nat.min_eq_right e]
        exact Nat.le_trans (Nat.min_le_right _ _) (enough a i)
      · rw [Nat.min_eq_left (by omega : n ≤ need b i)]
        exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ a)
    · omega
  obtain ⟨f,p⟩ := Classical.axiomOfChoice
    (fun i => describe i (l i) (reg n) ((reg_ok n).mono (by decide)) rfl)
  have c (i) : (f i).Conv (Compact.code n i) := (p i).2.2.1
  refine ⟨f,fun i => (p i).1,fun i => Nat.le_trans (p i).2.1 (Nat.min_le_right _ _),?_,?_,?_⟩
  · exact ((congr_read c (lhs n)).sub _).trans
      ((Linear.correct n).trans (congr_read c (rhs n)).symm)
  · intro i
    have z := (p i).2.2.2 KSub.identity
    rw [Con.sub_id,Con.sub_id,show size (reg n) = 1 from rfl] at z
    exact Nat.le_trans z (Nat.mul_le_mul_right _ (by omega))
  · intro i
    have z := (p i).2.2.2 (Linear.shift n)
    have y : size ((reg n).sub (Linear.shift n)) ≤ 80*n+23 := Linear.shift_size _
    exact Nat.le_trans z (Nat.mul_le_mul_right _ (by omega))

end TLCA12.Offset.Pattern.Parameter.Reuse
