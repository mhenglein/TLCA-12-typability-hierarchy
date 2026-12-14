import TLCA12.PairShapeProbeDelay
import TLCA12.PairShapeProbeWire
import TLCA12.PairShapeProbeRaise

/-! Only the receiving words on unused ports need covering.
The given terms and ports stay in place. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

variable [DecidableEq X] {p : V → Option Tm}

theorem supply {A : V → Con K .star} {B : E → Con K .star}
    (S : Action D r K) (ws : List (List X))
    (all : ∀ e, ¬ Cyclic.Used G e → G.take e ∈ ws)
    (out : ∀ v, (A v).Fits r) (inp : ∀ e, (B e).Fits r)
    (term : ∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v))
    (link : ∀ e, Cyclic.Used G e → S.run (G.take e) (B e) =
      S.run (G.give e) (A (G.src e))) : Dual.Literal D r G p := by
  classical
  obtain ⟨L,T,ρ,keep,full⟩ := cover S ws
  have extend (e) : ∃ Z : Con L .star, Z.Fits r ∧ (Cyclic.Used G e → Z = (B e).ren ρ) ∧
      T.run (G.take e) Z = T.run (G.give e) ((A (G.src e)).ren ρ) := by
    rw [keep]
    by_cases use : Cyclic.Used G e
    · exact ⟨_,(inp e).ren ρ,fun _ => rfl,by rw [keep,link e use]⟩
    obtain ⟨Z,fit,eq⟩ := full _ (all e use) _ (S.fit (G.give e) (out (G.src e)))
    exact ⟨Z,fit,fun used => False.elim (use used),eq⟩
  obtain ⟨Y,hy⟩ := Classical.axiomOfChoice extend
  refine ⟨L,T,fun v => (A v).ren ρ,Y,fun v => (out v).ren ρ,fun e => (hy e).1,
    ?_,fun e => (hy e).2.2⟩
  intro v t ht
  have view : (G.slots v).map Y = ((G.slots v).map B).map (Con.ren ρ) := by
    rw [List.map_map]
    exact List.map_congr_left (fun e he => (hy e).2.1 ⟨v,he⟩)
  rw [view]
  exact (term v t ht).ren ρ

theorem accept (fin : FiniteInputs G) (ok : Blocked D G) :
    Dual.Literal D r G (labels G.d) := by
  obtain ⟨ws,all⟩ := fin
  obtain ⟨K,S,read⟩ := signals D ws
  obtain ⟨P,h⟩ := Classical.axiomOfChoice (fun e => read _ (all e))
  have good := typing G (P := P) (fun e => (h e).1)
  apply larger _ (Nat.zero_le _)
  apply supply S ws (fun e _ => all e) (fun v => (good v).fits)
    (inputFit G (P := P) (fun e => (h e).1)) _ (wire ok h)
  intro v t eq
  cases eq
  exact good v

end TLCA12.Offset.PairShape.Probe
