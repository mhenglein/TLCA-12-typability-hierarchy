import TLCA12.WalkTestShape
import TLCA12.WalkTestTable

/-! An input at e carries the coordinate for appending e whenever
that coordinate was active at its supplier. The receiver can read it. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold
variable [DecidableEq E] {ps ms : List (List E)}
  {S : Action D 0 K} {P : List E → Con K .star}

def out (G : Diagram V E X) (P : List E → Con K .star) (v : V) (p : List E) :=
  if live G v p then P p else Fan.name K

def inp (G : Diagram V E X) (P : List E → Con K .star) (e : E) (p : List E) :=
  if live G (G.src e) p then P (e::p) else Fan.name K

def bundle (ps : List (List E)) (A : List E → Con K .star) :=
  Cyclic.tripleTy (Fan.name K) (rowTy A ps)

theorem inpFit (g : Table G ps S P) (e : E) (p : List E) :
    (inp G P e p).Fits 0 := by
  unfold inp
  split
  · exact g.fit _
  · exact Fan.good _ _

theorem inputFit (g : Table G ps S P) (e : E) :
    (bundle ps (inp G P e)).Fits 0 :=
  Cyclic.prodFits (Fan.good _ _) (rowFits (inpFit g e) ps)

def inputs (G : Diagram V E X) (ps : List (List E)) (P : List E → Con K .star) (v : V) :=
  (G.slots v).map (fun e => bundle ps (inp G P e))

theorem typing (g : Table G ps S P) (c : Covers ps ms) (hp : p ∈ ps) :
    Ranked 0 (inputs G ps P v) (entry G ps v p) (out G P v p) := by
  cases p with
  | nil =>
    rw [out,live,ite_eq_left rfl,g.base]
    exact (Fan.duplicate K 0).rename Nat.succ (by simp)
  | cons e p =>
    rw [entry,out]
    by_cases l : live G v (e::p)
    · rw [ite_eq_left l,ite_eq_left l]
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
      have slot : Ranked 0 (inputs G ps P v) (.var ((G.slots v).idxOf e))
          (bundle ps (inp G P e)) := .var (by simp [inputs,position l.1]) (inputFit g e)
      have h := getType (inpFit g e) (position (c.tail hp))
        (Cyclic.rightType (Fan.good _ _) (rowFits (inpFit g e) ps) slot)
      rwa [inp,ite_eq_left l.2] at h
    · rw [ite_eq_right l,ite_eq_right l]
      exact unit_typed

theorem localType (g : Table G ps S P) (c : Covers ps ms) (h : Clear D G ms) (v : V) :
    Ranked 0 (inputs G ps P v) (program G ps ms v) (bundle ps (out G P v)) := by
  apply Cyclic.tripleType unit_typed (rowType (fun _ hp => typing g c hp))
  suffices good : ∀ zs, (∀ p ∈ zs, p ∈ visible G ms v) →
      Ranked 0 (inputs G ps P v) (check (entry G ps v) zs) (Fan.name K) from
    good _ (fun _ z => z)
  intro zs
  induction zs with
  | nil => exact fun _ => unit_typed
  | cons p zs ih =>
    intro sub
    obtain ⟨mem,l,_⟩ := marked.mp (sub _ List.mem_cons_self)
    have j := typing (v := v) g c (c.full p mem)
    rw [out,ite_eq_left l,g.dead p (c.full p mem) (h p mem v l)] at j
    have self : Ranked 0 (inputs G ps P v) (.ap (entry G ps v p) (entry G ps v p))
        (Fan.name K) := .ap (.inst (Fan.name K) j (Fan.good _ _)) j
    exact .ap (.inst (Fan.name K) self (Fan.good _ _))
      (ih (fun q m => sub _ (List.mem_cons_of_mem _ m)))

end TLCA12.Offset.WalkTest
