import TLCA12.SchemeCriterion
import TLCA12.SchemeLabels

/-!
One pair of singleton words, two different hypotheses on commutation.
Empty, repeated, nested and conflicting requests are intentional.
-/
namespace TLCA12.Scheme.Checks
open FomegaCollapse

def any : Alphabet Bool := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩
def commuting : Alphabet Bool := ⟨Eq,fun _ => rfl,Eq.symm⟩

theorem apart : ¬ Compatible any [false] [true] := by
  intro h
  have e := h false true trivial
  simp [Comparable,watch,List.cons_prefix_cons] at e

theorem related : Compatible commuting [false] [true] := by
  intro a b e
  change a = b at e
  subst b
  cases a
  · exact Or.inr (by simp [watch])
  · exact Or.inl (by simp [watch])

theorem repeated (t : Tm) :
    Pattern any 0 [[false],[false]] [true] t ↔ Ordinary 0 2 t :=
  sameOrder (by simp [Free,apart]) _ _

theorem empty (t : Tm) :
    Pattern commuting 0 [] [] t ↔ Ordinary 0 0 t := sameOrder (by simp [Free]) _ _

theorem exact (j r : Nat) :
    Arrow commuting r [false] [true] (Tm.witness j) ↔ j < r := exactOrder related r j

theorem nested : Compatible any [true] [true,false] := by
  intro a b _
  exact Or.inl (by cases a <;> cases b <;> simp [watch,List.cons_prefix_cons])

theorem conflict (r : Nat) :
    ¬ Interpolates any r [([true],.arr (bot []) (bot [])),([true,false],bot [])] := by
  intro h
  exact (required h _ _ List.mem_cons_self _ _
    (List.mem_cons_of_mem _ List.mem_cons_self) nested).arr_all

theorem allAtZero :
    Interpolates any 0 [([false],bot []),([true],.arr (bot []) (bot [])),([false],bot [])] := by
  apply (interpolation any ?_).mpr
  · intro u A ha v B hb e
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha hb
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact .refl _ | exact (apart e).elim |
        have p := e false true trivial; simp [Comparable,watch,List.cons_prefix_cons] at p
  · intro u A h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact botFits
    · exact ⟨botFits,botFits⟩
    · exact botFits

theorem noItems (r : Nat) : EndAt r (term (.var 0) []) := by
  apply (compile r []).mpr
  exact ⟨[],bot [],by simp [Bounded],botFits,by simp⟩

private theorem lookup {r i V} {Γ : OCtx V} {B : Con V .star} {t : Tm}
    (f : Ranked r Γ t B) (e : t = .var i) : i < Γ.length := by
  induction f with
  | var h _ => cases e; exact (List.getElem?_eq_some_iff.mp h).choose
  | lam | ap => contradiction
  | inst _ _ _ ih | conv _ _ _ ih => exact ih e
  | gen _ _ ih => simpa [OCtx.wk] using ih e

theorem badIndex (r : Nat) : ¬ EndAt r (term (.var 0) [.test (.var 1)]) := by
  intro h
  obtain ⟨_,_,_,_,d⟩ := (compile r _).mp h
  obtain ⟨B,f⟩ := d _ List.mem_cons_self
  have g : Ranked r _ (.var 1) B := f
  have hlt := lookup g rfl
  exact Nat.lt_irrefl 1 hlt

end TLCA12.Scheme.Checks
