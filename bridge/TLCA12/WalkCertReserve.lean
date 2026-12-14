import TLCA12.WalkCertGrowth

/-! If one substitution exposes enough arrows, keep the excess in
front of the type at the next vertex. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest Spine
variable {D : Nat → Nat} {r : Nat}

theorem reserve {K : List Kind} {s : KSub K K} {A : Nat → Ty K}
    (k : Bounded r K) (u : KSub.Fits r s) (f : ∀ n, (A n).Fits r)
    (supply saved : Nat → Nat)
    (budget : ∀ n, saved n + supply n = D n + saved (n+1))
    (step : ∀ n, ((A n).sub s).Conv (pile (supply n) (A (n+1)))) :
    Realizes D r := by
  refine ⟨K,fun n => pile (saved n) (A n),s,KSub.identity,k,
    fun n => pile_fits (f n) _,u,fun ⦃_⦄ _ h => h,?_,?_⟩
  · intro X
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · intro n
    dsimp only
    rw [Con.sub_id,pile_sub,← pile_add,← budget,pile_add]
    exact pile_conv (step n) _

private def emit (b : Nat) : KSub [.star] [.star]
  | _, .top => pile b (.var .top)
  | _, .old z => nomatch z

theorem linear (h : Growth D 0) : Realizes D 0 := by
  obtain ⟨a,b,p⟩ := h
  simp only [tower_zero] at p
  apply reserve (K := [.star]) (A := fun _ => .var .top) (s := emit b)
    (by simp [Bounded,Kind.order]) _ (fun _ => Nat.le_refl _) (fun _ => b)
    (fun n => a + b*n - total D n)
  · intro n
    have u := p n
    have v := p (n+1)
    rw [total,Nat.mul_succ] at v ⊢
    omega
  · intro n
    exact .refl _
  · intro _ x _
    cases x with
    | top => exact pile_fits (A := Con.var (KVar.top (V := []) (k := .star))) (Nat.le_refl _) _
    | old y => cases y

theorem zero_iff : (graph D).Solution 0 ↔ Growth D 0 :=
  graph_iff.trans ⟨Realizes.growth,linear⟩

theorem zero_judgements : Judgements D 0 ↔ Growth D 0 :=
  judgement.trans ⟨Realizes.growth,linear⟩

def balance (D supply : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => balance D supply n + supply n - D n

theorem balance_step (supply : Nat → Nat) (h : ∀ n, D n ≤ supply n) (n : Nat) :
    balance D supply n + supply n = D n + balance D supply (n+1) := by
  have := h n
  rw [balance]
  omega

end TLCA12.Offset.Pattern.WalkRay
