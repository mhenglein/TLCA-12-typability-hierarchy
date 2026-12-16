import TLCA12.ParameterVariable

/-! Decide the exact minimum for all single variable requests,
even if one or both sides have no visible arrow. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} [DecidableEq X] {a b c : Form X} {w r : Nat}

def useWidth : Form X → Form X → Option Nat
  | .hole _, _ => some 0
  | .arr a b, c => width [(.arr a b,c)]

theorem no_useWidth (a b : Form X) :
    useWidth a b = none ↔ ¬∃ r, Pairs.Test a b r := by
  cases a with
  | hole x =>
    exact iff_of_false (by rw [useWidth]; simp)
      (fun h => h ⟨0,usage_iff.mpr ⟨[],bare x b 0⟩⟩)
  | arr a b => simp only [useWidth,no_width,Pairs.test]

theorem transfer (hr : 2 ≤ r) (v : Minimum (Equations [(.arr a b,c)] r) w) :
    Minimum (Usage (.arr a b) c r) w := by
  obtain ⟨K,e,q⟩ := v.1
  obtain ⟨j,p⟩ := (one_parameter [(.arr a b,c)]).mp ⟨r,equations_iff.mpr ⟨K,q⟩⟩
  have l := v.2 [j] (p.raise hr)
  refine ⟨⟨K,e,q.use⟩,?_⟩
  rintro (_|⟨k,V⟩) h
  · exact v.2 _ (usage_empty h)
  · exact Nat.le_trans l (Nat.succ_pos _)

theorem useWidth_iff (a b : Form X) (hr : 2 ≤ r) (w : Nat) :
    useWidth a b = some w ↔ Minimum (Usage a b r) w := by
  cases a with
  | hole x =>
    have u := Minimum.zero (P := Usage (.hole x) b r) (bare x b r)
    rw [useWidth]
    exact ⟨fun e => Option.some.inj e ▸ u,fun p => congrArg some (u.unique p)⟩
  | arr a c =>
    constructor
    · exact fun e => transfer hr ((width_iff _ hr _).mp e)
    · intro u
      cases h : useWidth (.arr a c) b with
      | none =>
        obtain ⟨K,_,q⟩ := u.1
        exact ((no_useWidth _ _).mp h ⟨r,usage_iff.mpr ⟨K,q⟩⟩).elim
      | some k =>
        rw [useWidth] at h
        exact congrArg some ((transfer hr ((width_iff _ hr k).mp h)).unique u)

end TLCA12.Offset.Pattern.Parameter
