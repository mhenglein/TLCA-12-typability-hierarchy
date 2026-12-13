import TLCA12.ReturnFinite
import TLCA12.CyclicTest

/-! Exact boundary of the two-lap certificate on a single loop,
and a noncommuting instance beyond the earlier criteria. -/
namespace TLCA12.Offset.Return
open Network Scheme

variable {X : Type} [DecidableEq X] {D : Alphabet X} {u v : List X}

def loop (u v : List X) : Diagram Unit Unit X :=
  ⟨fun _ => [()],fun _ => (),fun _ => u,fun _ => v⟩

private def one (u v : List X) : Selection (loop u v) where
  c := ⟨(),fun _ => True,id,fun _ => 0,trivial,by simp [Diagram.d,loop],by simp⟩
  edge := id
  slot _ := 0
  get := by intros; rfl
  src := by intros; rfl

omit [DecidableEq X] in
private theorem single (p : Selection (loop u v)) {es : List Unit} {x : Unit}
    (h : p.Segment es x) : es = [()] := by
  cases h with
  | start => rfl
  | next _ ne => exact False.elim (ne (Subsingleton.elim ..))

theorem loop_iff : Feedback D (loop u v) ↔ Compatible D u v := by
  have form : Form D (loop u v).give (loop u v).take [()] u v := by
    intro s t
    constructor
    · rintro ⟨m,⟨w,hs,hm⟩,e⟩
      exact ⟨w,hs,(show Same D m t from e).symm.trans hm⟩
    · exact fun h => ⟨t,h,Same.refl _⟩
  constructor
  · rintro ⟨p,es,seg,run⟩
    rw [single p seg] at run
    obtain ⟨s,m,t,l,r⟩ := run
    obtain ⟨_,_,a⟩ := (form _ _).mp l
    obtain ⟨_,b,_⟩ := (form _ _).mp r
    exact overlap (b.symm.trans a)
  · exact fun h => ⟨one u v,[()],.start,twice_iff.mpr ⟨u,v,form,h⟩⟩

def allDep : Alphabet Bool := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩
private instance : DecidableRel allDep.dep := fun _ _ => isTrue trivial

private theorem finiteUnit : FiniteGraph Unit := ⟨[()],by simp,by simp⟩

theorem strict :
    ∃ G : Diagram Unit Unit Bool, Feedback allDep G ∧ ¬ Cross allDep G ∧
      ¬ Schedulable allDep G := by
  let G := loop [false] [false,true]
  refine ⟨G,loop_iff.mpr ?_,?_,?_⟩
  · intro a b _
    left
    exact ⟨watch a b [true],(List.filter_append [false] [true]).symm⟩
  · intro h
    have e := (h () ()).watch_eq (a := false) (b := true) trivial
    simp [G,loop,watch] at e
  · intro ok
    have h := (Cyclic.check_iff (xs := [()]) (by simp) (by simp) finiteUnit).mpr ok
    have bad : Cyclic.check allDep G [()] = false := by decide
    simp [bad] at h

theorem mismatch :
    ¬ Feedback allDep (loop [false] [true]) := by
  intro f
  have ok := loop_iff.mp f false true trivial
  simp [watch,Comparable] at ok

theorem check_loops :
    check allDep (fun _ : Unit => [false]) (fun _ => [false,true]) [()] = true ∧
    check allDep (fun _ : Unit => [false]) (fun _ => [true]) [()] = false := by decide

end TLCA12.Offset.Return
