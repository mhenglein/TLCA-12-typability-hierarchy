import TLCA12.ParameterFiller

/-! Account for the two substitution columns, the readings of
the original and moved fillings, and a two-line derivation. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def budget (n b : Nat) := 512*(n+1)^2*2^b

theorem charge (n b : Nat) :
    6*n + 1 + (80*n+23 + 1) + (n+1)*plainSize n b +
    (2*(6*n+1) + 3*((n+1)*movedSize n b + n) + ((n+2)*plainSize n b + (n+1)) + 4)
    ≤ budget n b := by
  unfold budget plainSize movedSize
  have a := Nat.le_mul_of_pos_right (102*n+32) (Nat.pow_pos (by decide : 0 < 2) (n := b))
  have u : (360*n^2 + 562*n + 110)*2^b ≤ 512*(n+1)^2*2^b := by
    apply Nat.mul_le_mul_right
    have y : 512*(n+1)^2 = 512*n^2 + 1024*n + 512 := by grind
    rw [y];omega
  apply Nat.le_trans _ u
  have v : (360*n^2 + 562*n + 110)*2^b =
      (2*n+3)*((24*n+2)*2^b) + 3*(n+1)*((104*n+24)*2^b) + (102*n+32)*2^b := by grind
  rw [v]
  grind

theorem witness (hb : 0 < b ∨ n = 0) :
    ∃ (f : Nat → Ty (ctx n)) (p : Nat), Charge.Bill n 3 f (Linear.shift n) p ∧
      (∀ i, uses (f i) ≤ need b i) ∧ Charge.total n f (Linear.shift n) p ≤ budget n b := by
  obtain ⟨f,o,u,v,x,y⟩ := fillings hb
  let U := ((lhs n).read f).sub (Linear.shift n)
  let Z := (rhs n).read f
  have d : Bounded 3 (ctx n) := by
    intro j e
    obtain rfl := List.mem_singleton.mp e
    exact reg_ok_bound _
  have z := Form.read.ok o (rhs n)
  have a := (Form.read.ok o (lhs n)).sub (Linear.shift_three n)
  have w : Written 3 [U] (.var 0) Z
      (line [U] (.var 0) U + line [U] (.var 0) Z) := .conv (.var rfl a) v z
  refine ⟨f,_,⟨d,o,Linear.shift_three n,w⟩,u,?_⟩
  apply Nat.le_trans _ (charge n b)
  apply Nat.add_le_add
  · have j := sum_bound (List.range (n+1)) (fun i => size (f i)) _ x
    rw [List.length_range] at j
    have g : (ctx n |>.map Cost.kinds).sum = 6*n+1 := (Nat.add_zero _).trans (header_size n)
    have r : ((slots (ctx n)).map (fun x => size (Linear.shift n x.2) +
        size (KSub.identity x.2))).sum = size (Linear.shift n .top) + 1 := Nat.add_zero _
    unfold dataSize
    rw [g,r]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right (Linear.shift_size n) _) _) j
  · have p : size U ≤ (n+1)*movedSize n b + n := by
      unfold U
      rw [← read_sub]
      exact (read_size n y).1
    have q : size Z ≤ (n+2)*plainSize n b + (n+1) := (read_size n x).2
    change (Cost.kinds (Reg n) + 0 + (size U + 0) + 1 + size U + 1) +
      (Cost.kinds (Reg n) + 0 + (size U + 0) + 1 + size Z + 1) ≤ _
    rw [header_size]
    omega

theorem Cap.raise (u : Cap n h m) (l : h ≤ p) (v : m ≤ q) : Cap n p q := by
  obtain ⟨V,g,s,a,w,b,e⟩ := u
  exact ⟨V,g,s,a,w,fun i j => Nat.le_trans (b i j) l,Nat.le_trans e v⟩

theorem upper (l : n ≤ (h+1)*b) : Cap n h (budget n b) := by
  have q : 0 < b ∨ n = 0 := by
    by_cases e : b = 0
    · rw [e,Nat.mul_zero] at l;omega
    · omega
  obtain ⟨f,p,u,v,z⟩ := witness q
  refine ⟨ctx n,f,Linear.shift n,p,u,?_,z⟩
  intro i e
  apply Nat.le_trans (v i)
  rcases q with a|a
  · exact needed a i (by omega)
  · obtain rfl : i = 0 := by omega
    simp [need]

end TLCA12.Offset.Pattern.Parameter.Reuse
