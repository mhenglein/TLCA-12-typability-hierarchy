import TLCA12.ParameterCapacity

/-! A shift of size d increasing the observation by one precludes
an integer increase at any smaller positive displacement. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine
variable {K V : List Kind} {i j k : Kind}

abbrev Grid := Nat → Nat → Nat

def Jump (f : Grid) (d a b : Nat) :=
  ∃ n : Nat, ∀ i j : Nat, n ≤ i → n ≤ j → f (i+d) j + a = f i (j+d) + b

variable {f g : Grid} {d a b h : Nat}

theorem Jump.times (u : Jump f d a b) (m : Nat) : Jump f (m*d) (m*a) (m*b) := by
  obtain ⟨n,e⟩ := u
  refine ⟨n,?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    intro i j p q
    have l := e (i+m*d) j (by omega) q
    have r := ih i (j+d) p (by omega)
    rw [show j+d+m*d = j+(m*d+d) by omega] at r
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc i]
    omega

theorem Jump.unique (u : Jump f d 0 1) (v : Jump f h a b) (l : 0 < h) (r : h < d) :
    False := by
  obtain ⟨m,p⟩ := u.times h
  obtain ⟨n,q⟩ := v.times d
  have i := p (m+n) (m+n) (by omega) (by omega)
  have j := q (m+n) (m+n) (by omega) (by omega)
  rw [Nat.mul_comm h d,Nat.mul_zero,Nat.mul_one] at i
  by_cases e : b ≤ a
  · have := Nat.mul_le_mul_left d e
    omega
  · have t := Nat.mul_le_mul_left d (show a+1 ≤ b by omega)
    rw [Nat.mul_succ] at t
    omega

def Represent (f : Grid) (d i : Nat) (g : Grid) :=
  ∃ c n : Nat, ∀ p q : Nat, n ≤ p → n ≤ q →
    f (i+p) (d-i+q) = g p q + c

theorem Represent.ne_zero (u : Jump f d 0 1) {i : Nat}
    (v : Represent f d i (fun _ _ => 0)) : False := by
  obtain ⟨m,p⟩ := u
  obtain ⟨n,c,q⟩ := v
  have e := p (i+(m+c)) (d-i+(m+c)) (by omega) (by omega)
  rw [Nat.add_assoc i,Nat.add_assoc (d-i),q _ _ (by omega) (by omega),
    q _ _ (by omega) (by omega)] at e
  dsimp only at e
  omega

theorem Represent.same (u : Jump f d 0 1) {i j : Fin d} (l : i.val < j.val)
    (v : Represent f d i.val g) (w : Represent f d j.val g) : False := by
  obtain ⟨c,m,p⟩ := v
  obtain ⟨e,n,q⟩ := w
  apply Jump.unique (h := j.val - i.val) (a := c) (b := e) u _ (by omega) (by omega)
  refine ⟨d+m+n,?_⟩
  intro x y hx hy
  have a := p (x-i.val) (y-(d-j.val)) (by omega) (by omega)
  have b := q (x-i.val) (y-(d-j.val)) (by omega) (by omega)
  rw [show i.val+(x-i.val) = x by omega,
    show d-i.val+(y-(d-j.val)) = y+(j.val-i.val) by omega] at a
  rw [show j.val+(x-i.val) = x+(j.val-i.val) by omega,
    show d-j.val+(y-(d-j.val)) = y by omega] at b
  omega

end TLCA12.Offset.Pattern.Parameter
