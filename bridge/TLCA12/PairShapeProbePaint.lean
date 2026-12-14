import TLCA12.PairShapeProbeDetector
import TLCA12.PairShapeProbeTyping

/-! One parameter can meet infinitely many closed demands. It
suffices to specify a single positive generator w. Every word
incompatible with w must produce the second label. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

open Adapter Palette Mismatch Spectrum

variable [DecidableEq X]

theorem paint (D : Alphabet X) (w : List X) {k : Kind} {A B : Con [] k}
    (ha : A.Fits r) (hb : B.Fits r) :
    ∃ (K : List Kind) (S : Action D r K) (P : Con K k), P.Fits r ∧
      (∀ u, Divides D w u → P.sub (S.seq u) = A.ren (fromEmpty K)) ∧
      (∀ u, ¬ Compatible D u w → P.sub (S.seq u) = B.ren (fromEmpty K)) := by
  obtain ⟨M,yes,no⟩ := Probe.detector D w
  let F := attachAt (alwaysYes D) (voidMachineAt D r k) B hb
  obtain ⟨K,S,P,fit,read⟩ := (attachAt M F A ha).realize ha.order
  refine ⟨K,S,P,fit,?_,?_⟩
  · intro u h
    rw [← runAt_seq]
    exact read _ _ (pickedAt M F A ha ((yes u).mpr h))
  · intro u h
    rw [← runAt_seq]
    apply read
    rw [skippedAt M F A ha ((no u).mpr h)]
    exact pickedAt (alwaysYes D) (voidMachineAt D r k) B hb trivial

def Signal (S : Action D 0 K) (w : List X) (P : Con K .star) :=
  P.Fits 0 ∧ P.sub (S.seq w) = dupTy K ∧
    ∀ u, ¬ Compatible D u w → P.sub (S.seq u) = Fan.name K

theorem signals (D : Alphabet X) (ws : List (List X)) :
    ∃ (K : List Kind) (S : Action D 0 K), ∀ w ∈ ws, ∃ P, Signal S w P := by
  induction ws with
  | nil => exact ⟨[],.idle ..,by simp⟩
  | cons w ws ih =>
    obtain ⟨K,S,P,fit,yes,no⟩ := paint D w (Fan.duplicate [] 0).fits (Fan.good [] 0)
    obtain ⟨L,T,all⟩ := ih
    refine ⟨K ++ L,sumAction S T,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · refine ⟨P.ren (localRen K L),fit.ren _,?_,?_⟩
      · rw [sumAction_seq_left,yes _ ⟨[],by rw [List.append_nil]; exact .refl _⟩]
        rfl
      · intro u bad
        rw [sumAction_seq_left,no u bad]
        rfl
    · obtain ⟨Q,hq,one,two⟩ := all v h
      refine ⟨Q.ren (outerRen K L),hq.ren _,?_,?_⟩
      · rw [sumAction_seq_right,one]
        rfl
      · intro u bad
        rw [sumAction_seq_right,two u bad]
        rfl

end TLCA12.Offset.PairShape.Probe
