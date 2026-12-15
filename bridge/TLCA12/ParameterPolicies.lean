import TLCA12.ParameterCanon

/-! At a larger order bound the same proof has the same cost. Keep
both policies explicit when stating the two quadratic rates. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

variable {p m : Nat}

theorem raise_written {Γ : OCtx V} {x : Tm} {A : Ty V} {q : Nat}
    (w : Written q Γ x A p) (h : q ≤ r) : Written r Γ x A p := by
  induction w with
  | var e a => exact .var e (a.mono h)
  | ap _ _ u v => exact .ap u v
  | lam _ o u => exact .lam u (o.mono h)
  | gen _ e u => exact .gen u (Nat.le_trans e h)
  | inst a _ o u => exact .inst a u (o.mono h)
  | conv _ e o u => exact .conv u e (o.mono h)

def Both (n r m : Nat) :=
  ∃ (f : Nat → Ty (ctx n)) (s t : KSub (ctx n) (ctx n)) (p : Nat),
    Bounded r (ctx n) ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ Written r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) p ∧
    dataSize n f s t + p ≤ m

theorem BinaryCost.both (v : BinaryCost n r m) : Both n r m := by
  obtain ⟨f,s,p,b,o,w,h,l⟩ := v
  refine ⟨f,s,KSub.identity,p,b,o,w,fun ⦃_⦄ _ e => e,?_,?_,l⟩
  · intro A
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Con.sub_id]; exact h

theorem Both.lower (hn : 0 < n) (v : Both n r m) :
    (3*n+4)*(2*n+1)+2*n+3 ≤ m := by
  obtain ⟨f,s,t,p,_,_,_,_,h,u,e⟩ := v
  apply Nat.le_trans _ e
  apply cost _ h hn u
  intro i x
  cases x with
  | top => exact Nat.le_of_eq (reg_args n).symm
  | old x => cases x

theorem upper (n : Nat) (h : 3 ≤ r) : BinaryCost n r (400*n^2 + 605*n + 104) := by
  obtain ⟨f,s,p,b,o,w,y,l⟩ := quadratic n
  exact ⟨f,s,p,fun i e => Nat.le_trans (b i e) h,fun i => (o i).mono h,
    fun ⦃_⦄ x _ => (w x (LiftSite.bound b x)).mono h,raise_written y h,l⟩

theorem rates (hn : 0 < n) (hr : 3 ≤ r) :
    (∀ m, (Both n r m ∨ BinaryCost n r m) → (3*n+4)*(2*n+1)+2*n+3 ≤ m) ∧
    Both n r (400*n^2 + 605*n + 104) ∧ BinaryCost n r (400*n^2 + 605*n + 104) := by
  have p := upper n hr
  exact ⟨fun _ v => Both.lower hn (v.elim id BinaryCost.both),p.both,p⟩

theorem sharp_gap (hn : 0 < n) :
    (∀ r ≤ 2, ∀ m, Raw.CostAt n r m ↔ 10*2^n + 5 ≤ m+n) ∧
    (∀ r ≥ 3, Raw.CostAt n r (400*n^2 + 605*n + 104)) :=
  ⟨fun _ l _ => Charge.minimum hn l,fun _ h => (upper n h).forget⟩


end TLCA12.Offset.Pattern.Parameter.Linear
