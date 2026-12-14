import TLCA12.WalkTestLive

/-! Tuples indexed by histories. Repeated coordinates have the same value. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold

variable {α : Type} {ps : List α} {A : α → Con K .star} {f : α → Tm} {Γ : OCtx K}

def rows (f : α → Tm) : List α → Tm
  | [] => unit
  | p :: ps => Cyclic.triple (f p) (rows f ps) unit

def rowTy (A : α → Con K .star) : List α → Con K .star
  | [] => Fan.name K
  | p :: ps => Cyclic.tripleTy (A p) (rowTy A ps)

theorem rowFits (fit : ∀ p, (A p).Fits 0) (ps : List α) : (rowTy A ps).Fits 0 := by
  induction ps with
  | nil => exact Fan.good _ _
  | cons p ps ih => exact Cyclic.prodFits (fit p) ih

theorem rowSub {L : List Kind} (A : α → Con K .star) (σ : KSub K L) (ps : List α) :
    (rowTy A ps).sub σ = rowTy (fun p => (A p).sub σ) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [rowTy,Cyclic.prodSub,ih]; rfl

theorem rowType (h : ∀ p ∈ ps, Ranked 0 Γ (f p) (A p)) :
    Ranked 0 Γ (rows f ps) (rowTy A ps) := by
  induction ps with
  | nil => exact unit_typed
  | cons p ps ih =>
    exact Cyclic.tripleType (h _ List.mem_cons_self)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))) unit_typed

theorem rowNormal (normal : ∀ p, (f p).Normal) (ps : List α) :
    (rows f ps).Normal := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact Cyclic.tripleNormal (normal p) ih (by trivial)

def get : Nat → Tm → Tm
  | 0, x => Cyclic.left x
  | i+1, x => get i (Cyclic.right x)

variable {x y : Tm} {i : Nat} {a : α}

theorem getType (fit : ∀ p, (A p).Fits 0) (look : ps[i]? = some a)
    (h : Ranked 0 Γ x (rowTy A ps)) : Ranked 0 Γ (get i x) (A a) := by
  induction ps generalizing i x with
  | nil => simp at look
  | cons p ps ih =>
    cases i with
    | zero =>
      obtain rfl : p = a := by simpa using look
      exact Cyclic.leftType (fit _) (rowFits fit _) h
    | succ i =>
      exact ih (i := i) (x := Cyclic.right x) (by simpa using look)
        (Cyclic.rightType (fit _) (rowFits fit _) h)

theorem getSub (i : Nat) (x : Tm) (σ : Nat → Tm) :
    (get i x).sub σ = get i (x.sub σ) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

theorem getNeutral (i : Nat) (h : Walk.Neutral x) : Walk.Neutral (get i x) := by
  induction i generalizing x with
  | zero => exact ⟨⟨h.1,trivial,h.2⟩,by simp [get,Cyclic.left]⟩
  | succ i ih => exact ih ⟨⟨h.1,trivial,h.2⟩,by simp [Cyclic.right]⟩

theorem getSteps (i : Nat) (h : Steps x y) : Steps (get i x) (get i y) := by
  induction i generalizing x y with
  | zero => exact .ap h (.refl _)
  | succ i ih => exact ih (.ap h (.refl _))

theorem readRow (look : ps[i]? = some a) (f : α → Tm) (σ : Nat → Tm) :
    Steps (get i ((rows f ps).sub σ)) ((f a).sub σ) := by
  induction ps generalizing i with
  | nil => simp at look
  | cons p ps ih =>
    rw [rows,Cyclic.tripleCut]
    cases i with
    | zero =>
      obtain rfl : p = a := by simpa using look
      exact Cyclic.leftSteps ..
    | succ i =>
      exact (getSteps i (Cyclic.rightSteps ..)).trans (ih (by simpa using look))

theorem position [BEq α] [LawfulBEq α] (h : a ∈ ps) : ps[ps.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h),List.getElem_idxOf]

end TLCA12.Offset.WalkTest
