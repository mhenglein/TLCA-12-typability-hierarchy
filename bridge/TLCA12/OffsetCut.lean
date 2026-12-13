import TLCA12.OffsetTreeBad
import TLCA12.OffsetJoin
import TLCA12.OffsetLoop

/-! A complete criterion for sound composition. Even testing only
normal labels and allowing any order after cutting gives the same test. -/
namespace TLCA12.Offset
open FomegaCollapse Scheme

variable {E X : Type} [DecidableEq X] {D : Alphabet X} {r : Nat}

def Coherent (D : Alphabet X) (ws : List (List X)) :=
  ∀ u ∈ ws, ∀ v ∈ ws, Compatible D u v

def HasResult (m : Tm) :=
  ∃ (i : Nat) (K : List Kind) (A : Con K .star), Ranked i [] m A

theorem notLoop : ¬ HasResult (.ap Fan.delta Fan.delta) := by
  rintro ⟨_,_,_,h⟩
  exact Fan.noLoop h

namespace Fan
variable {es : List E} {w : E → List X}

/-- The same test is necessary even when every single supplier
is fixed to the normal self-application abstraction. -/
def DeltaSafe (D : Alphabet X) (r : Nat) (es : List E) (w : E → List X) :=
  ∀ t : Tm, t.Normal → Checked D r es w (fun _ => delta) t →
    HasResult (plug es (fun _ => delta) t)

theorem fan (D : Alphabet X) (r : Nat) (es : List E) (w : E → List X) :
    DeltaSafe D r es w ↔ Coherent D (es.map w) := by
  constructor
  · intro safe u hu v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,hn,e,checked⟩ := clash ha hb bad
    exact notLoop (e ▸ safe t hn (checked r))
  · intro h t _ checked
    exact ⟨r,cut (align checked (commonList.mp h))⟩

theorem exact (D : Alphabet X) (r : Nat) (es : List E) (w : E → List X) :
    (∀ f m, Checked D r es w f m ↔ Ordinary r es f m) ↔ Coherent D (es.map w) := by
  constructor
  · intro h
    exact (fan D r es w).mp (fun t _ c => ⟨r,cut ((h _ t).mp c)⟩)
  · exact fun h _ _ => ⟨fun g => align g (commonList.mp h),fun g => admit g D w⟩

end Fan

namespace Composition

def Safe (D : Alphabet X) (r : Nat) (U : Shape X) :=
  ∀ p : Program, p.normal → Checks D r U p → HasResult p.value

theorem sameOrder {U : Shape X} (h : Coherent D U.words) (r : Nat) (p : Program) :
    Checks D r U p ↔ Ordinary D r U p := by
  constructor
  · rintro ⟨K,S,A,g⟩
    obtain ⟨z,hz⟩ := commonList.mp h
    exact ⟨K,_,specialize g (z := z) hz⟩
  · rintro ⟨K,A,g⟩
    exact ⟨K,_,A,g⟩

theorem failure {U : Shape X} (h : ¬ Coherent D U.words) (r : Nat) :
    ∃ p : Program, p.normal ∧ Checks D r U p ∧ p.value = .ap Fan.delta Fan.delta ∧
      ¬ HasResult p.value := by
  obtain ⟨a,h⟩ := Classical.not_forall.mp h
  obtain ⟨ha,h⟩ := Classical.not_imp.mp h
  obtain ⟨b,h⟩ := Classical.not_forall.mp h
  obtain ⟨hb,neg⟩ := Classical.not_imp.mp h
  obtain ⟨p,hn,e,g⟩ := loop ha hb neg r
  exact ⟨p,hn,g,e,e.symm ▸ notLoop⟩

theorem safe_iff (D : Alphabet X) (r : Nat) (U : Shape X) :
    Safe D r U ↔ Coherent D U.words := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨p,n,g,_,neg⟩ := failure bad r
    exact neg (all p n g)
  · intro h p _ g
    obtain ⟨K,A,f⟩ := (sameOrder h r p).mp g
    exact ⟨r,K,A,cut f⟩

theorem exact (D : Alphabet X) (r : Nat) (U : Shape X) :
    (∀ p, Checks D r U p ↔ Ordinary D r U p) ↔ Coherent D U.words := by
  constructor
  · intro h
    apply (safe_iff D r U).mp
    intro p _ g
    obtain ⟨K,A,f⟩ := (h p).mp g
    exact ⟨r,K,A,cut f⟩
  · exact fun h => sameOrder h r

end Composition
end TLCA12.Offset
