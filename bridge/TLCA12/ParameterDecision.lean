import TLCA12.ParameterEmpty
import TLCA12.DecisionForms

/-! The exact minimum at every order from two on. The result none
means that there is no solution at any order. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {ps : Pairs X} {r w : Nat}

theorem Minimum.unique {P : List Kind → Prop} {i j : Nat}
    (u : Minimum P i) (v : Minimum P j) : i = j := by
  obtain ⟨K,rfl,e⟩ := u.1
  obtain ⟨V,rfl,h⟩ := v.1
  exact Nat.le_antisymm (u.2 V h) (v.2 K e)

theorem Minimum.zero {P : List Kind → Prop} (e : P []) : Minimum P 0 :=
  ⟨⟨[],rfl,e⟩,fun _ _ => Nat.zero_le _⟩

theorem Minimum.one {P : List Kind → Prop} (e : ¬ P []) (h : ∃ j, P [j]) :
    Minimum P 1 := by
  obtain ⟨j,h⟩ := h
  refine ⟨⟨[j],rfl,h⟩,?_⟩
  rintro (_|⟨_,_⟩) p
  · exact (e p).elim
  · exact Nat.succ_pos _

variable [DecidableEq X]

def width (ps : Pairs X) : Option Nat :=
  if (echo ps).check 0 then some 0
  else if ps.check 1 then some 1
  else none

theorem no_width (ps : Pairs X) :
    width ps = none ↔ ¬∃ r, ps.Solvable r := by
  unfold width
  split
  · rename_i e
    have p := close_echo ((Pairs.check_iff _ _).mp e)
    exact iff_of_false (by decide) (fun z => z ⟨0,equations_iff.mpr ⟨[],p⟩⟩)
  · rw [Pairs.collapse,← Pairs.check_iff]
    split <;> simp_all

theorem width_iff (ps : Pairs X) (hr : 2 ≤ r) (w : Nat) :
    width ps = some w ↔ Minimum (Equations ps r) w := by
  by_cases h : width ps = none
  · rw [h]
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨K,_,u⟩,_⟩
    exact (no_width _).mp h ⟨r,equations_iff.mpr ⟨K,u⟩⟩
  have v : ∃ i, ps.Solvable i := Classical.byContradiction (fun z => h ((no_width _).mpr z))
  have m : ps.check 1 = true := (Pairs.check_iff _ _).mpr (Pairs.collapse.mp v)
  rw [width,ite_eq_left m]
  split <;> rename_i z <;> rw [Pairs.check_iff,← empty_iff ps r] at z
  · have u := Minimum.zero (P := Equations ps r) ‹_›
    exact ⟨fun e => Option.some.inj e ▸ u,fun p => congrArg some (u.unique p)⟩
  · obtain ⟨j,q⟩ := (one_parameter ps).mp v
    have u := Minimum.one (P := Equations ps r) ‹_› ⟨j,q.raise hr⟩
    exact ⟨fun e => Option.some.inj e ▸ u,fun p => congrArg some (u.unique p)⟩

end TLCA12.Offset.Pattern.Parameter
