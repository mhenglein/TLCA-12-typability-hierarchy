import TLCA12.PaletteExecute
import TLCA12.PaletteFamily
import TLCA12.PaletteSelect

/-! Recover all equations at once. Invert the generic tuple only
after generalizing and selecting a common pair for each function.
Projection after packing reduces to a variable. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Fold Adapter

variable {C X : Type} {D : Alphabet X} {b k n r : Nat} {K : List Kind}
  {w : Wiring C b k n} {ts : Fin b → Fin n → Tm} {word : C → List X}
  {T : Site C b → Con [] .star} {F : Fin b → Con [] .star} {S : Action D r K}
  {xs : List C} {todo : List (Site C b)}

def Selected (S : Action D r K) (word : C → List X) (w : Wiring C b k n)
    (ts : Fin b → Fin n → Tm) (T : Site C b → Con [] .star) (g : Fin b)
    (B A : Con K .star) :=
  Ranked r [B] (body k (ts g)) A ∧ ∀ c,
    Ranked r [S.run (word c) A] (.var 0) ((T (g,c)).ren (fromEmpty K)) ∧
    ∃ U : Fin k → Con K .star,
      Ranked r (List.ofFn U) (pack k) (S.run (word c) B) ∧
      ∀ i y j, w (g,c) i = some (y,j) →
        Ranked r [(T y).ren (fromEmpty K)] (project j.val (.var 0)) (U i)

theorem selectGroup [DecidableEq C] (L : Templates k ts F)
    (results : ∀ z, Result w L T z) (hr : 1 ≤ r) (all : ∀ c, c ∈ xs)
    {q : Con K (arity xs)} (hq : q.Fits r)
    (sel : ∀ c, q.sub (S.seq (word c)) = projection xs c K) (g : Fin b) :
    ∃ B A, Selected S word w ts T g B A := by
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (fun c => results (g,c))
  obtain ⟨B,A,_,m,use⟩ := family (P := (L g).P) (Q := (L g).Q)
    a hr (L g).fit (L g).typed all word S hq sel
  refine ⟨B,A,m,fun c => ?_⟩
  obtain ⟨U,out,inp,read⟩ := ha c
  refine ⟨changeInput (use c).1 ((out.mono hr).ren _),
    fun i => (U i).ren (fromEmpty K),?_,fun i y j e => ((read i y j e).mono hr).ren _⟩
  have h := (inp.mono hr).ren (fromEmpty K)
  rw [List.map_ofFn] at h
  exact Mismatch.useAt (use c).2 h

theorem projectGroups {A B : Fin b → Con K .star}
    (joined : ∀ g, Selected S word w ts T g (B g) (A g)) :
    Admits D r word w ts := by
  obtain ⟨U,hU⟩ := Classical.axiomOfChoice (fun g => openBody (joined g).1)
  obtain ⟨V,hV⟩ := Classical.axiomOfChoice hU
  refine ⟨K,S,U,V,fun g i => ((hV g).1 i).fits,fun g => (hV g).2.1,?_⟩
  rintro ⟨g,c⟩ i ⟨a,d⟩ j e
  obtain ⟨H,packt,read⟩ := ((joined g).2 c).2
  have give := expose S (word d) [] (V a) j (hV a).2.2
    ((joined a).2 d).1 (read i _ j e)
  have take := expose S [] (word c) H i packt (.var rfl packt.fits) ((hV g).1 i)
  exact Mismatch.useAt take give

variable [DecidableEq C] [DecidableEq X]

theorem decode (plan : Plan (deps w) [] todo) (all : ∀ z, z ∈ todo)
    (fin : FiniteGraph C) (sep : ∀ c d, Compatible D (word c) (word d) → c = d)
    (hr : 1 ≤ r) {j : Nat} (h : Ordinary j 1 (program w ts todo)) :
    Admits D r word w ts := by
  obtain ⟨_,_,_,len,g⟩ := h
  have ord := descend ⟨_,_,_,len,g.omega⟩ (Nat.le_refl 1)
  obtain ⟨F,L,T,results⟩ := decodeCalls plan all ord
  obtain ⟨cs,nd,cover⟩ := fin
  obtain ⟨K,S,q,fit,sel⟩ := interpolateAt (D := D) cs nd word (fun c => projection cs c [])
    (fun ⦃_ _⦄ _ _ ne ok => ne (sep _ _ ok).symm)
    (fun c _ => (chooseFits c cs botFits).mono hr) (Nat.le_trans (low cs) hr)
  have pick (c) : q.sub (S.seq (word c)) = projection cs c K :=
    (sel c (cover c)).trans (projectionRen c (fromEmpty K))
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice (selectGroup L results hr cover fit pick)
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice hB
  exact projectGroups hA

end TLCA12.Offset.Palette
