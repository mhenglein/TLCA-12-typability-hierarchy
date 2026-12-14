import TLCA12.PaletteCriterion

/-! A single vertex can support arbitrarily long finite computations
with no increase in the least positive order. -/
namespace TLCA12.Offset.Palette.Chain
open Scheme Network LongPath

def alphabet : Alphabet Nat := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩

def net (n : Nat) : Diagram Unit (Fin n) Nat where
  slots _ := List.finRange n
  src _ := ()
  give e := [e.val]
  take e := [e.val+1]

def code (n : Nat) : Codes (net n) (Fin (n+1)) where
  word i := [i.val]
  send e := e.castSucc
  recv e := e.succ
  give _ := rfl
  take _ := rfl

theorem separated (n : Nat) : (code n).Separate alphabet := by
  intro i j ok
  have h := ok i.val j.val trivial
  simp only [code,Comparable,watch,List.filter_cons,decide_eq_true_eq,List.filter_nil,
    true_or,or_true,ite_true,List.singleton_prefix_cons_iff] at h
  exact Fin.ext (h.elim id Eq.symm)

theorem length {n m : Nat} {x y : Unit × Fin (n+1)}
    (h : Walk (code n).graph x y m) : x.2.val + m = y.2.val := by
  induction h with
  | nil => rfl
  | snoc _ e ih =>
    obtain ⟨i,_,eq,rfl⟩ := (code n).step.mp e
    rw [← eq,Nat.add_succ,ih]
    rfl

theorem acyclic (n : Nat) : Acyclic (code n).graph := by
  rintro y ⟨m,h⟩
  have eq := length h
  omega

theorem reach (n m : Nat) (h : m ≤ n) :
    Walk (code n).graph ((),0) ((),⟨m,by omega⟩) m := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    let e : Fin n := ⟨m,h⟩
    exact .snoc (ih (by omega)) ((code n).step.mpr
      ⟨e,List.mem_finRange e,rfl,rfl⟩)

def Feasible (n m : Nat) :=
  ∃ x y es s t, es.length = m ∧ LongPath.Route (net n) x es y ∧
    Return.Path alphabet (net n).give (net n).take es s t

theorem exactLength (n m : Nat) : Feasible n m ↔ m ≤ n := by
  constructor
  · intro h
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨x,y,w⟩ := (Codes.positive_iff (separated n) m).mp h
      have e := length w
      omega
  · intro h
    obtain ⟨es,size,route,path⟩ := (code n).path alphabet (reach n m h)
    exact ⟨_,_,es,_,_,size,route,path⟩

theorem descends (n r : Nat) (hr : 1 ≤ r) :
    Lowers (fun i => At alphabet i (net n)) r :=
  Palette.lower ⟨[()],by simp,by simp⟩
    ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩
    ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
    (fun _ _ _ _ _ => Subsingleton.elim ..) (separated n) (acyclic n) hr

theorem nonuniform {n : Nat} (h : 2 ≤ n) {u v : List Nat} :
    ¬ Adapter.Uniform (net n) u v := by
  intro same
  have e := (same.give ⟨0,by omega⟩).trans (same.give ⟨1,h⟩).symm
  simp [net] at e

end TLCA12.Offset.Palette.Chain
