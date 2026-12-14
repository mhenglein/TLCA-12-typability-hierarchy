import TLCA12.SpanTestZero

/-! The local derivations may use positive orders if the two substitution actions fit order zero. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network Adapter PairShape

variable {X Y Z V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet Y} {F : Alphabet Z} {a b : List Y} {c d : List Z}

variable {K W : List Kind} {s t : KSub K K} {r : Nat}

theorem larger (h : Bounded 0 K) : Bounded r K :=
  fun j u => Nat.le_trans (h j u) (Nat.zero_le _)

theorem fitHigher {u : KSub K W} (h : Bounded 0 K) (f : KSub.Fits 0 u) :
    KSub.Fits r u := by
  intro j x _
  obtain rfl := varStar h x
  exact (f x (Nat.le_refl 0)).mono (Nat.zero_le _)

theorem Factors.higher (h : Bounded 0 K) (a : Factors 0 s t) : Factors r s t := by
  obtain ⟨P,Q,d,f,g,u,hp,hq,fd,ff,fg,fu,fix,l,z⟩ := a
  have e : Bounded 0 (Q ++ P) := by
    intro j v
    exact (List.mem_append.mp v).elim (hq j) (hp j)
  exact ⟨P,Q,d,f,g,u,larger hp,larger hq,fitHigher hp fd,fitHigher h ff,
    fitHigher h fg,fitHigher e fu,fix,l,z⟩

theorem firstOrderActions {A : V → Con K .star} {B : E → Con K .star}
    (g : Common G p r s t A B) (h : Bounded 0 K) (u : KSub.Fits 0 s) (v : KSub.Fits 0 t)
    (c : Commute s t) : One G p r :=
  eliminateSupplier g ((zeroFactors h u v c).higher h)

end TLCA12.Offset.SpanTest
