import TLCA12.SpanTestZero
import TLCA12.PairShapeExact

/-! Three tests of solvability for uniform word pairs at order zero. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network Adapter PairShape

variable {X Y Z V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet Y} {F : Alphabet Z} {a b : List Y} {c d : List Z}

def Accepts (G : Diagram V E X) (D : Alphabet Y) (a b : List Y) (p : V → Option Tm) :=
  At D 0 (withWords G a b) p

theorem constantWords (G : Diagram V E X) (a b : List Y) :
    Uniform (withWords G a b) a b := ⟨fun _ => rfl,fun _ => rfl⟩

theorem again {K : List Kind} {s t : KSub K K} {A : V → Con K .star}
    {B : E → Con K .star} {r : Nat} (u : Common G p r s t A B) (a b : List Y) :
    Common (withWords G a b) p r s t A B :=
  ⟨u.bounded,u.first,u.second,u.out,u.input,u.term,u.edge⟩

theorem back {K : List Kind} {s t : KSub K K} {A : V → Con K .star}
    {B : E → Con K .star} {r : Nat} (u : Common (withWords G a b) p r s t A B) :
    Common G p r s t A B :=
  ⟨u.bounded,u.first,u.second,u.out,u.input,u.term,u.edge⟩

theorem three [DecidableEq Y] :
    Accepts G D a b p ↔ AnyPair G p 0 ∧
      (Compatible D a b → One G p 0) ∧ (Divides D b a → AtOrder 0 G.d p) := by
  have u := constantWords G a b
  constructor
  · intro h
    refine ⟨?_,fun g => ?_,fun e => (ordinary_iff u e).mp h⟩
    · obtain ⟨K,s,t,A,B,v⟩ := forget u h
      exact ⟨K,s,t,A,B,back v⟩
    · obtain ⟨K,t,A,B,v⟩ := zero.mp (compatible u g h)
      exact ⟨K,t,A,B,back v⟩
  · rintro ⟨⟨K,s,t,A,B,v⟩,g,l⟩
    by_cases e : Divides D b a
    · exact Offset.free D (l e)
    by_cases k : Compatible D a b
    · obtain ⟨W,z,C,H,q⟩ := g k
      exact fromOne u e ⟨W,z,C,H,again q _ _⟩
    exact (any_iff u k).mpr ⟨K,s,t,A,B,again v _ _⟩

end TLCA12.Offset.SpanTest
