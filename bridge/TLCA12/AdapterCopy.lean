import TLCA12.AdapterNetwork
import TLCA12.FoldProject

/-! Replace each vertex by one copy and each occurrence by its own
pin. Uniformity and ordinary cycles transfer to this expansion. -/
namespace TLCA12.Offset.Adapter
open Network Fold

variable {V E X : Type} {G : Diagram V E X} {u v : List X}

def single (G : Diagram V E X) : Layout G where
  width _ := 1
  arity w := (G.slots w).length
  slot _ i := i.val
  port w i := (G.slots w).get i
  get _ i := List.getElem?_eq_getElem i.isLt
  tag _ _ := ⟨0,Nat.zero_lt_succ _⟩

def embed (G : Diagram V E X) (w : V) : (single G).Cell := ⟨w,⟨0,Nat.zero_lt_succ _⟩⟩

theorem Uniform.singleCopy (h : Uniform G u v) : Uniform (single G).expand u v :=
  ⟨fun _ => h.give _,fun _ => h.take _⟩

theorem liftWalk {s t : V} {n : Nat} (h : Network.Walk G.d s t n) :
    Network.Walk (single G).expand.d (embed G s) (embed G t) n := by
  induction h with
  | nil => exact .nil
  | @snoc a b _ _ step ih =>
    apply Network.Walk.snoc ih
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp step
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp he
    subst e
    apply List.mem_map.mpr
    let j : Fin (single G |>.arity b) := ⟨i,hi⟩
    exact ⟨⟨b,j⟩,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩

theorem liftCycle (h : ¬ Acyclic G.d) : ¬ Acyclic (single G).expand.d := by
  intro ac
  apply h
  rintro w ⟨n,step⟩
  exact ac _ ⟨n,liftWalk step⟩

end TLCA12.Offset.Adapter
