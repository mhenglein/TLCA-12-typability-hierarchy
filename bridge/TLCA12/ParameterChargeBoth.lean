import TLCA12.ParameterActionPrice

/-! Charge both lines, both substitutions and the full list of fillings.
There is no charge for the conversion path itself. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def amount (n k e c f : Nat) :=
  (k*e + k*(2*c) + (n+1)*f) +
  (2*(k*e) + 3*((n+1)*(f*c) + n) + ((n+2)*(f*c)+(n+1)) + 4)

theorem header_total (K : List Kind) (l : ∀ k ∈ K, kinds k ≤ a) :
    (K.map Cost.kinds).sum ≤ K.length*a := by
  induction K with
  | nil => simp
  | cons k K ih =>
    have b := l k List.mem_cons_self
    have p := ih (fun j z => l j (List.mem_cons_of_mem _ z))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def Within (n : Nat) (K : List Kind) (m : Nat) :=
  ∃ (f : Nat → Ty K) (s t : KSub K K) (p : Nat),
    Bounded 2 K ∧ (∀ i, (f i).Fits 2) ∧ KSub.Fits 2 s ∧ KSub.Fits 2 t ∧
    Commute s t ∧
    Written 2 [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) p ∧
    dataSize n f s t + p ≤ m

theorem Within.raise (x : Within n K p) (l : p ≤ m) : Within n K m := by
  obtain ⟨f,s,t,c,d,u,a,b,y,w,z⟩ := x
  exact ⟨f,s,t,c,d,u,a,b,y,w,Nat.le_trans z l⟩

def Paid (n : Nat) (f : Nat → Ty K) (s t : KSub K K) (m : Nat) :=
  ∃ p : Nat, Bounded 2 K ∧ (∀ i, (f i).Fits 2) ∧ KSub.Fits 2 s ∧ KSub.Fits 2 t ∧
    Commute s t ∧
    Written 2 [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) p ∧
    dataSize n f s t + p ≤ m

theorem paid {s t : KSub K K} {f : Nat → Ty K} {r b c C : Nat}
    (d : Machine q C s t) (pos : 0 < C)
    (l : K.length ≤ b) (u : 6*q+1 ≤ a)
    (i : C ≤ c) (o : ∀ j, Light r (f j))
    (v : (((lhs n).read f).sub s).Conv (((rhs n).read f).sub t)) :
    Paid n f s t (amount n b a c r) := by
  let U := ((lhs n).read f).sub s
  let Z := ((rhs n).read f).sub t
  have fits (j) : (f j).Fits 2 := (o j).1
  have sz (j) : size (f j) ≤ r := Nat.le_of_succ_le (o j).2
  have hu : U.Fits 2 := (Form.read.ok fits (lhs n)).sub d.left
  have hz : Z.Fits 2 := (Form.read.ok fits (rhs n)).sub d.right
  have w : Written 2 [U] (.var 0) Z (line [U] (.var 0) U + line [U] (.var 0) Z) :=
    .conv (.var rfl hu) v hz
  refine ⟨_,d.low,fits,d.left,d.right,d.comm,w,?_⟩
  have head : (K.map Cost.kinds).sum ≤ b*a :=
    Nat.le_trans (header_total K d.header) (Nat.mul_le_mul l u)
  have col := Nat.le_trans (column_charge d) (Nat.mul_le_mul l (Nat.mul_le_mul_left 2 i))
  have bills := sum_bound (List.range (n+1)) (fun j => size (f j)) r sz
  rw [List.length_range] at bills
  have x : size U ≤ (n+1)*(r*c) + n := by
    unfold U
    rw [← read_sub]
    exact (read_size n (f := fun j => (f j).sub s) (m := r*c)
      (fun j => Nat.le_trans (spend (f j) (c := C) (fun ⦃_⦄ y => (d.price y).1) pos)
        (Nat.mul_le_mul (sz j) i))).1
  have y : size Z ≤ (n+2)*(r*c) + (n+1) := by
    unfold Z
    rw [← read_sub]
    exact (read_size n (f := fun j => (f j).sub t) (m := r*c)
      (fun j => Nat.le_trans (spend (f j) (c := C) (fun ⦃_⦄ y => (d.price y).2) pos)
        (Nat.mul_le_mul (sz j) i))).2
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add head col) bills)
  simp only [line,Tm.nodes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem charged {s t : KSub K K} {f : Nat → Ty K} {r b c C : Nat}
    (d : Machine q C s t) (pos : 0 < C)
    (l : K.length ≤ b) (u : 6*q+1 ≤ a)
    (i : C ≤ c) (o : ∀ j, Light r (f j))
    (v : (((lhs n).read f).sub s).Conv (((rhs n).read f).sub t)) :
    Within n K (amount n b a c r) :=
  ⟨f,s,t,paid d pos l u i o v⟩

end TLCA12.Offset.Pattern.Parameter.Motion
