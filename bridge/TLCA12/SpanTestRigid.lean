import TLCA12.SpanTestSplit

/-! A variable use between two exposed arrows cannot change the
domain or codomain up to conversion. The key inversion is Peng's. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

open Spine

private theorem vac {T Y Z : Con K .star} (h : Ranked.VacPrefix T (.arr Y Z)) :
    T = .arr Y Z := by cases h; rfl

theorem arrows {U T Y Z : Con K .star}
    (h : Ranked r [.arr U T] (.var 0) (.arr Y Z)) :
    U.Conv Y ∧ T.Conv Z := by
  have a := Ranked.var_core h (P := .arr U T) rfl
    (A := .arr (nf U) (nf T)) (by trivial) (by rw [nf_arr]; exact .base _)
  rw [nf_arr] at a
  have eq : (nf U).arr (nf T) = (nf Y).arr (nf Z) := vac a
  obtain ⟨u,t⟩ := Con.arr.inj eq
  refine ⟨(conv_nf U).trans ?_,(conv_nf T).trans ?_⟩
  · rw [u]; exact (conv_nf _).symm
  · rw [t]; exact (conv_nf _).symm

theorem noDescent (T : Con K .star) (u : KSub K K) :
    ¬ T.Conv (.arr (T.sub u) (T.sub u)) := by
  intro eq
  have lower (n : Nat) : value (steps u n T) + n = value T := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := steps_conv u n eq
      have e (k) : steps u k (.arr (T.sub u) (T.sub u)) =
          .arr (steps u (k+1) T) (steps u (k+1) T) := by
        induction k with
        | zero => rfl
        | succ k a => rw [steps,a]; rfl
      rw [e] at h
      have a := value_conv h
      rw [value_arr] at a
      omega
  have := lower (value T + 1)
  omega

end TLCA12.Offset.SpanTest
