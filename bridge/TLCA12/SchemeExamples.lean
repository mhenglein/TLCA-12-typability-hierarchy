import TLCA12.SchemeTests

/-!
Check the prefix criterion by an independent description of compatibility.
The two closed test types both have explicit inhabitants at order zero.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {D : Alphabet X} {u v : List X}

theorem Same.post (h : Same D u v) (w : List X) :
    Same D (u ++ w) (v ++ w) := by
  induction h with
  | refl => exact .refl _
  | cons _ ih => exact .cons ih
  | swap e => exact .swap e
  | trans _ _ ih jh => exact .trans ih jh

theorem common [DecidableEq X] :
    Compatible D u v ↔ ∃ x y, Same D (u ++ x) (v ++ y) := by
  constructor
  · intro h
    obtain ⟨p,x,y,a,b,e⟩ := factor h
    refine ⟨y,x,(a.post _).trans (.trans ?_ (b.post _).symm)⟩
    rw [List.append_assoc,List.append_assoc]
    exact (exchange e).pre _
  · rintro ⟨x,y,h⟩ a b d
    have e := h.watch_eq d
    simp only [watch,List.filter_append] at e
    have s := List.prefix_append (watch a b u) (watch a b x)
    have t := List.prefix_append (watch a b v) (watch a b y)
    rw [show watch a b u ++ watch a b x = watch a b v ++ watch a b y from e] at s
    exact List.prefix_or_prefix_of_prefix s t

namespace Checks

def poly : Con [] .star := .all .star (.arr (.var .top) (.var .top))

private theorem polyFits : poly.Fits 0 :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem inhabited :
    Ranked 0 [] (.lam (.var 0)) poly ∧
    Ranked 0 [] (.lam (.var 0)) (.arr poly poly) :=
  ⟨.gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _),
    .lam (.var rfl polyFits) polyFits⟩

theorem chooseBoth :
    ∃ (V : List Kind) (S : Action any 0 V) (P : Con V .star), P.Fits 0 ∧
      S.run [false] P = poly.ren (fromEmpty V) ∧
      S.run [true] P = (Con.arr poly poly).ren (fromEmpty V) := by
  have f := (separation any [[false]] [true] 0).mpr (by simp [Free,apart])
  obtain ⟨V,S,P,p,a,b⟩ := f poly (.arr poly poly) polyFits ⟨polyFits,polyFits⟩
  exact ⟨V,S,P,p,a _ List.mem_cons_self,b⟩

theorem cannotChooseBoth (r : Nat) :
    ¬ Interpolates commuting r [([false],poly),([true],.arr poly poly)] := by
  intro h
  exact (required h _ _ List.mem_cons_self _ _
    (List.mem_cons_of_mem _ List.mem_cons_self) related).symm.arr_all

end Checks
end TLCA12.Scheme
