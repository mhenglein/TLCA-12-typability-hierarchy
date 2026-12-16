import TLCA12.ParameterPeriod

/-! A power-of-two delay with gain one forces a long period,
even if the fillings and substitutions have arbitrarily high order. -/
namespace TLCA12.Offset.Pattern.Parameter.Parity
open FomegaCollapse Spine Scheme SpanTest
variable {K V : List Kind} {s t : KSub K K} {i j : Kind} {n d : Nat}

variable {A : Ty K} {p q a b : Nat}

theorem odd_multiple (h : ¬ 2^(n+1) ∣ p) :
    ∃ u, u % 2 = 1 ∧ p ∣ 2^n*u := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_one] at h
    refine ⟨p,?_,by rw [Nat.pow_zero,Nat.one_mul]; exact Nat.dvd_refl _⟩
    omega
  | succ n ih =>
    by_cases z : 2 ∣ p
    · obtain ⟨k,rfl⟩ := z
      rw [Nat.pow_succ'] at h
      obtain ⟨u,o,l⟩ := ih (p := k) (fun d => h (Nat.mul_dvd_mul_left _ d))
      refine ⟨u,o,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left _ l
    · exact ⟨p,by omega,Nat.dvd_mul_left _ _⟩

theorem long_period (h : Commute s t) (g : Jump (trace s t A) (2^n) 0 1)
    (l : ReturnAt s a p) (r : ReturnAt t b q) :
    2^(n+1) ∣ p ∨ 2^(n+1) ∣ q := by
  by_cases hp : 2^(n+1) ∣ p
  · exact Or.inl hp
  by_cases hq : 2^(n+1) ∣ q
  · exact Or.inr hq
  obtain ⟨u,up,w⟩ := odd_multiple hp
  obtain ⟨v,vq,z⟩ := odd_multiple hq
  have o : u*v % 2 = 1 := by rw [Nat.mul_mod,up,vq]
  have dp : p ∣ u*v * 2^n := by
    rw [Nat.mul_comm (u*v),← Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd w _
  have dq : q ∣ u*v * 2^n := by
    rw [Nat.mul_comm u v,Nat.mul_comm (v*u),← Nat.mul_assoc]
    exact Nat.dvd_mul_right_of_dvd z _
  obtain ⟨c,e⟩ := g.times (u*v)
  have x := e (a+c) (b+c) (by omega) (by omega)
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at x
  have y := ((l.multiple dp).later (Nat.le_add_right a c)).row h A (b+c)
  have v' : parity (trace s t A (a+c) (b+c+u*v*2^n)) = parity (trace s t A (a+c) (b+c)) :=
    (r.multiple dq).later (Nat.le_add_right b c) _
  have eq := congrArg Fin.val (y.trans v'.symm)
  rw [x] at eq
  simp only [parity] at eq
  omega

theorem cap (h : Commute s t) (g : Jump (trace s t A) (2^n) 0 1) :
    2^(n+1) ≤ states K := by
  obtain ⟨_,_,l,b,e⟩ := period s
  obtain ⟨_,_,r,a,u⟩ := period t
  rcases long_period h g e u with x|x
  · exact Nat.le_trans (Nat.le_of_dvd l x) b
  · exact Nat.le_trans (Nat.le_of_dvd r x) a

theorem finite_delay {f : Nat → Ty K} (h : Commute s t)
    (v : Pairs.Holds f s t (lhs n) (rhs n)) : 2^(n+1) ≤ states K := by
  have u := unwrap (f := f) (n := n) (d := 1) h v
  rw [Nat.one_mul] at u
  exact cap h (u.gain h)

end TLCA12.Offset.Pattern.Parameter.Parity
