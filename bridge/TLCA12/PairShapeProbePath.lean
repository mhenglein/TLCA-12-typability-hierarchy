import TLCA12.PairShapeProbeReject
import TLCA12.LongPathRoute

/-! Tie the local compatibility test to the original walk relation.
The two ports may coincide, as may any of the three vertices. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

open LongPath Return

def TwoSteps (D : Alphabet X) (G : Diagram V E X) :=
  ∃ v z es s t, es.length = 2 ∧ LongPath.Route G v es z ∧ Path D G.give G.take es s t

theorem blocked_iff [DecidableEq X] : Blocked D G ↔ ¬ TwoSteps D G := by
  constructor
  · rintro h ⟨v,z,es,s,t,len,route,path⟩
    cases route with
    | nil => simp at len
    | @cons _ _ e _ he tail =>
      cases tail with
      | nil => simp at len
      | @cons y _ f _ hf _ =>
        obtain ⟨m,⟨_,_,p⟩,_,⟨_,q,_⟩,_⟩ := path
        exact h y f hf e he (overlap (p.symm.trans q))
  · intro h v f hf e he ok
    obtain ⟨a,b,eq,_⟩ := Return.join ok
    exact h ⟨G.src e,v,[e,f],G.give e ++ a,G.take f ++ b,rfl,
      .cons he (.cons hf (.nil _)),
      G.take e ++ a,⟨a,.refl _,.refl _⟩,G.take f ++ b,⟨b,eq,.refl _⟩,.refl _⟩

theorem absent [DecidableEq X] (h : At D r G (labels G.d)) : ¬ TwoSteps D G :=
  blocked_iff.mp (reject h)

end TLCA12.Offset.PairShape.Probe
