import TLCA12.ParameterSize

/-! Count a full description of the data and the two-line derivation
under the repository's unshared cost convention. Count only the hole
names 0 through n, which are exactly the names read by the family. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

def dataSize (n : Nat) (f : Nat → Ty V) (s t : KSub V V) : Nat :=
  (V.map Cost.kinds).sum + ((slots V).map (fun x => size (s x.2) + size (t x.2))).sum +
  ((List.range (n+1)).map (fun i => size (f i))).sum

def Budget (n r m : Nat) :=
  ∃ (V : List Kind) (f : Nat → Ty V) (s t : KSub V V) (p : Nat),
    Bounded r V ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧
    Written r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) p ∧
    dataSize n f s t + p ≤ m

theorem context_size (V : List Kind) : V.length ≤ (V.map Cost.kinds).sum := by
  induction V with
  | nil => exact Nat.le_refl _
  | cons j V ih =>
    have pos : 0 < Cost.kinds j := by cases j <;> exact Nat.succ_pos _
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem written_context {r p : Nat} {Γ : OCtx V} {t : Tm} {A : Ty V}
    (e : Written r Γ t A p) : V.length ≤ p := by
  have h := context_size V
  cases e <;> unfold line <;> omega

theorem budget_lower {r m : Nat} (hr : r ≤ 1) (hn : 0 < n)
    (h : Budget n r m) : 2^n + 2^n ≤ m := by
  obtain ⟨V,f,s,t,p,d,u,hs,ht,c,e,z⟩ := h
  have a := usage_lower (K := V) hr hn ⟨f,s,t,d,u,hs,ht,c,writable.mpr ⟨p,e⟩⟩
  have b := written_context e
  have k := context_size V
  unfold dataSize at z
  omega

def image (n : Nat) := 8*n*n + 20*n + 3
def dataBound (n : Nat) := 6*n + 1 + (image n + 1) + (n+1)*(1 + 32*n)
def inputBound (n : Nat) := (n+1)*(image n + 32*n) + n
def outputBound (n : Nat) := (n+2)*(1 + 32*n) + (n+1)
def proofBound (n : Nat) := 2*(6*n + 1) + 3*inputBound n + outputBound n + 4

theorem sum_bound (xs : List Nat) (f : Nat → Nat) (m : Nat)
    (h : ∀ i, f i ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ m]
    exact Nat.add_le_add (h i) ih

theorem data_bound (n : Nat) :
    dataSize n (code n) (tick n) KSub.identity ≤ dataBound n := by
  have h := sum_bound (List.range (n+1)) (fun i => size (code n i)) (1+32*n)
    (fun i => fill_size (reg n) i)
  rw [List.length_range] at h
  have z : (ctx n |>.map Cost.kinds).sum = 6*n+1 := (Nat.add_zero _).trans (header_size n)
  have q : ((slots (ctx n)).map (fun x => size (tick n x.2) +
      size (KSub.identity x.2))).sum = image n + 1 :=
    (Nat.add_zero _).trans (congrArg (· + 1) (tick_size n))
  unfold dataSize dataBound
  rw [z,q]
  exact Nat.add_le_add_left h _

end TLCA12.Offset.Pattern.Parameter.Compact
