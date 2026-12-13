import TLCA12.AdapterIncompatible
import TLCA12.CyclicCriterion

/-! Retaining an incompatible comparison differs from removing it.
An ordinary solution at the same order is guaranteed precisely when
there is no composable pair of slot occurrences. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Scheme Network Return

variable {V E X : Type} {G : Diagram V E X} {D : Alphabet X}
  {u v : List X} {r : Nat}

def Shallow (G : Diagram V E X) :=
  ∀ w e, e ∈ G.slots w → G.slots (G.src e) = []

theorem shortSchedule (h : Uniform G u v) (short : Shallow G) : Schedulable D G := by
  let s (w : V) := if (G.slots w).isEmpty then [] else v
  refine ⟨s,?_⟩
  intro w e mem
  have notEmpty : (G.slots w).isEmpty = false := by
    cases g : G.slots w with
    | nil => simp [g] at mem
    | cons => rfl
  refine ⟨[],u,?_,?_⟩
  · rw [h.take,List.append_nil]
    simp only [s,notEmpty,Bool.false_eq_true,ite_false]
    exact .refl _
  · rw [h.give,List.append_nil]
    simp only [s,short w e mem,List.isEmpty_nil,ite_true,List.nil_append]
    exact .refl _

theorem shallow_iff [DecidableEq X] (h : Uniform G u v) (inc : ¬ Compatible D u v) :
    Schedulable D G ↔ Shallow G := by
  refine ⟨?_,shortSchedule h⟩
  rintro ⟨s,ok⟩ w e mem
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro f used
  obtain ⟨a,b,_,out⟩ := ok w e mem
  obtain ⟨c,_,in',_⟩ := ok _ f used
  rw [h.give] at out
  rw [h.take] at in'
  have eq := out.trans (in'.post b)
  rw [List.append_assoc] at eq
  exact inc (overlap eq)

theorem sharing_iff [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (h : Uniform G u v) (inc : ¬ Compatible D u v) :
    (∀ p, At D r G p ↔ AtOrder r G.d p) ↔ Shallow G :=
  (Cyclic.criterion (D := D) (r := r) fin ports _ (fun _ e => e.test)
    (fun _ e => e)).trans (shallow_iff h inc)

theorem gap [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (h : Uniform G u v) (inc : ¬ Compatible D u v) (deep : ¬ Shallow G) :
    Cyclic.Counter D G :=
  Cyclic.failure fin ports (fun ok => deep ((shallow_iff h inc).mp ok))

/-- On a compatible cyclic graph the taking word must divide the
giving word on the left for a schedule to exist. -/
def Divides (D : Alphabet X) (v u : List X) := ∃ z, Same D u (v ++ z)

theorem constant (h : Uniform G u v) (pref : Divides D v u) : Schedulable D G := by
  obtain ⟨z,eq⟩ := pref
  refine ⟨fun _ => v,?_⟩
  intro w e _
  exact ⟨[],z,by rw [h.take,List.append_nil]; exact .refl _,
    by rw [h.give,List.append_nil]; exact eq⟩

private theorem rises {f : V → Nat} (edge : ∀ x y, x ∈ G.d y → f x < f y) :
    Acyclic G.d := by
  rintro x ⟨n,loop⟩
  have gain {y z : V} {k : Nat} (path : Network.Walk G.d y z k) :
      f y + k ≤ f z := by
    induction path with
    | nil => exact Nat.le_refl _
    | snoc _ hx ih => have step := edge _ _ hx; omega
  have limit := gain loop
  omega

theorem prefix_of_cycle [DecidableEq X] (h : Uniform G u v) (ok : Compatible D u v)
    (cyc : ¬ Acyclic G.d) (sched : Schedulable D G) : Divides D v u := by
  obtain ⟨s,plan⟩ := sched
  apply Cyclic.divides
  intro a b dep
  rcases ok a b dep with small|large
  · have le : (watch a b v).length ≤ (watch a b u).length := by
      apply Nat.le_of_not_lt
      intro gt
      apply cyc
      apply rises (f := fun w => (watch a b (s w)).length)
      intro x y mem
      obtain ⟨e,used,rfl⟩ := List.mem_map.mp mem
      obtain ⟨w,z,left,right⟩ := plan y e used
      have one := congrArg List.length (left.watch_eq dep)
      have two := congrArg List.length (right.watch_eq dep)
      simp only [h.give,h.take,watch,List.filter_append,List.length_append] at one two
      unfold watch at *
      omega
    obtain ⟨w,e⟩ := small
    rw [← e,List.length_append] at le
    have nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [nil,List.append_nil] at e
    rw [e]
    exact ⟨[],List.append_nil _⟩
  · exact large

end TLCA12.Offset.Adapter
