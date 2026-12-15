import TLCA12.ParameterSensitive

/-! The arity of a changed free variable must be paid for in
applications or in kind annotations. Orders are unrestricted. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

def ports : Kind → Nat
  | .star => 0
  | .arr i j => max (2 * args i) (ports j)

theorem arity_size (i : Kind) : 2 * args i + 1 ≤ Cost.kinds i := by
  induction i with
  | star => exact Nat.le_refl _
  | arr i j _ v =>
    have := Raw.kind_pos i
    rw [args,Cost.kinds]
    omega

theorem ports_size (i : Kind) : ports i ≤ Cost.kinds i := by
  induction i with
  | star => exact Nat.zero_le _
  | arr i j _ v =>
    have := arity_size i
    rw [ports,Cost.kinds]
    omega

def Controls (a b : KSub V W) (n k : Nat) :=
  ∀ ⦃j⦄ (x : KVar V j), (a x = b x ∧ ports j ≤ k) ∨ n ≤ args j

variable {a b : KSub V W} {k : Nat}

theorem Controls.lift (h : Controls a b n k) (i : Kind) :
    Controls (a.lift i) (b.lift i) n (k + Cost.kinds i) := by
  intro j x
  cases x with
  | top => exact .inl ⟨rfl,Nat.le_add_left_of_le (ports_size _)⟩
  | old x =>
    rcases h x with ⟨p,q⟩|l
    · exact .inl ⟨congrArg (Con.ren KRen.wk) p,Nat.le_add_right_of_le q⟩
    · exact .inr l

theorem charge (A : Con V j) (h : Controls a b n k) :
    (A.sub a = A.sub b ∧ ports j ≤ k + size A) ∨
    2 * n + 1 ≤ size A + max (2 * args j) k := by
  induction A generalizing W k with
  | var x =>
    rcases h x with ⟨p,q⟩|l
    · exact .inl ⟨p,by omega⟩
    · right;rw [size];omega
  | @ap V i j f x p q =>
    have u := Raw.leaves_pos x
    have v := Raw.leaves_cost x
    rw [size]
    rcases p h with ⟨e,t⟩ | l
    · rw [ports] at t
      rcases q h with ⟨g,_⟩ | w
      · left
        exact ⟨by rw [Con.sub,Con.sub,e,g],by omega⟩
      · right;omega
    · rw [args] at l
      right;omega
  | arr A B p q =>
    simp only [size,args,ports]
    rcases p h with ⟨e,_⟩ | l
    · rcases q h with ⟨v,_⟩ | w
      · exact .inl ⟨by rw [Con.sub,Con.sub,e,v],Nat.zero_le _⟩
      · simp only [args] at w
        right;omega
    · simp only [args] at l
      right;omega
  | @lam V i j x ih =>
    rw [size,ports,args]
    rcases ih (h.lift i) with ⟨e,v⟩|l
    · have := arity_size i
      exact .inl ⟨congrArg Con.lam e,by omega⟩
    · right;omega
  | @all V i x ih =>
    rw [size,ports,args]
    rcases ih (h.lift i) with ⟨e,v⟩|l
    · exact .inl ⟨congrArg (Con.all i) e,Nat.zero_le _⟩
    · rw [args] at l
      right;omega

end TLCA12.Offset.Pattern.Parameter.Linear
