import TLCA12.ParameterAcross

/-! An upper bound on the largest substitution image controls the
raw cost of applying the entire substitution, including under binders. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {s : KSub K V} {c : Nat}

def MaxImage (c : Nat) (s : KSub K V) := ∀ ⦃i⦄ (z : KVar K i), size (s z) ≤ c

theorem MaxImage.lift (v : MaxImage c s) (p : 0 < c) (j : Kind) :
    MaxImage c (s.lift j) := by
  intro k z
  cases z with
  | top => exact p
  | old z => rw [KSub.lift,size_ren];exact v z

theorem join_le {x y a b : Nat} (p : 0 < c) (l : x ≤ a*c) (r : y ≤ b*c) :
    x+y+1 ≤ (a+b+1)*c := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem spend (A : Con K i) (v : MaxImage c s) (p : 0 < c) :
    size (A.sub s) ≤ size A * c := by
  induction A generalizing V with
  | var z => rw [Con.sub,size,Nat.one_mul];exact v z
  | ap _ _ u w | arr _ _ u w =>
    rw [Con.sub,size,size]
    exact join_le p (u v) (w v)
  | lam _ u | all _ _ u =>
    rw [Con.sub,size,size]
    exact join_le p (Nat.le_mul_of_pos_right _ p) (u (v.lift p _))

theorem column_charge {s₁ t₁ : KSub W W} (x : Machine q c s₁ t₁) :
    ((slots W).map (fun z => size (s₁ z.2) + size (t₁ z.2))).sum ≤ W.length*(2*c) := by
  rw [← slots_length W]
  generalize slots W = xs
  induction xs with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨u,v⟩ := x.price z.2
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

end TLCA12.Offset.Pattern.Parameter.Motion
