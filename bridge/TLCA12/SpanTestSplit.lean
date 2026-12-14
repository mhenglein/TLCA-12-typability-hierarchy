import TLCA12.SpanTestFactor

/-! No commutation is needed if the supplier fixes the older
parameters and the receiver acts only on those older parameters. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

theorem separate {u : KSub (Q ++ P) (Q ++ P)} {d : KSub P P}
    (op : Bounded r P) (oq : Bounded r Q) (fu : KSub.Fits r u)
    (fd : KSub.Fits r d) (keep : Fixes P Q u) :
    Factors r u (extend d Q) := by
  refine ⟨P,Q,d,KSub.identity,KSub.identity,u,op,oq,fd,
    fun ⦃_⦄ _ h => h,fun ⦃_⦄ _ h => h,fu,keep,?_,?_⟩
  · intro j x
    rw [Con.sub_id]
    exact .refl _
  · intro j x
    rw [Con.sub_id]
    exact .refl _

theorem liftId (P Q : List Kind) : extend (KSub.identity (V := P)) Q = KSub.identity := by
  induction Q with
  | nil => rfl
  | cons j Q ih =>
    rw [extend,ih]
    funext i x
    cases x <;> rfl

theorem allBound (ok : Bounded r K) (f : KSub.Fits r s) : Factors r s KSub.identity := by
  have eq : K ++ ([] : List Kind) = K := List.append_nil K
  suffices ∀ (Q : List Kind) (h : Bounded r (Q ++ []))
      (u : KSub (Q ++ []) (Q ++ [])), KSub.Fits r u → Factors r u KSub.identity from by
    specialize this K
    rw [eq] at this
    exact this ok s f
  intro Q h u a
  rw [List.append_nil] at h
  have b := separate (P := []) (Q := Q) (u := u) (d := KSub.identity)
    (by simp [Bounded]) h a (by intro i x; cases x) (by intro i x; cases x)
  rwa [liftId] at b

theorem allFree (ok : Bounded r K) (f : KSub.Fits r t) : Factors r KSub.identity t :=
  separate (P := K) (Q := []) ok (by simp [Bounded]) (fun ⦃_⦄ _ h => h) f
    (fun ⦃_⦄ _ => rfl)

end TLCA12.Offset.SpanTest
