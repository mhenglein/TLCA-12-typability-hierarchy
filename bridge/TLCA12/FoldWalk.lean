import TLCA12.FoldLayout
import TLCA12.ReturnHierarchy

/-! A nonempty closed walk indexed in traversal order, from zero
through last inclusive. No injectivity, finiteness of the ambient
graph, or global enumeration of incoming ports is required. -/
namespace TLCA12.Offset.Fold
open Network Scheme Return

def prev (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => i

structure Tour {V E X : Type} (G : Diagram V E X) where
  last : Nat
  owner : Nat → V
  port : Nat → E
  slot : Nat → Nat
  atSlot : ∀ i, i ≤ last → (G.slots (owner i))[slot i]? = some (port i)
  link : ∀ i, i ≤ last → G.src (port i) = owner (prev last i)

namespace Tour
variable {X V E : Type} {G : Diagram V E X} (w : Tour G)

def ports := (List.range (w.last+1)).map w.port

def idx (i : Nat) : Fin (w.last+1) := ⟨min i w.last,by omega⟩

theorem val {i : Nat} (hi : i ≤ w.last) : (w.idx i).val = i := Nat.min_eq_left hi

theorem before {i : Nat} (hi : i ≤ w.last) : prev w.last i ≤ w.last := by
  cases i <;> simp [prev] <;> omega

def used (v : V) := ∃ i, i ≤ w.last ∧ w.owner i = v

open Classical in
noncomputable def count (v : V) := if w.used v then w.last+1 else 0

private theorem exists_pick (v : V) (i : Fin (w.count v)) :
    ∃ k, k ≤ w.last ∧ w.owner k = v ∧ (w.owner i.val = v → k = i.val) := by
  have h := i.isLt
  unfold count at h
  split at h
  next active =>
    by_cases hv : w.owner i.val = v
    · exact ⟨i.val,Nat.lt_succ_iff.mp h,hv,fun _ => rfl⟩
    · obtain ⟨k,hk,e⟩ := active
      exact ⟨k,hk,e,fun eq => False.elim (hv eq)⟩
  next => omega

noncomputable def pick (v : V) (i : Fin (w.count v)) :=
  Classical.choose (w.exists_pick v i)

noncomputable def layout : Layout G where
  width _ := w.last+1
  arity := w.count
  slot v i := w.slot (w.pick v i)
  port v i := w.port (w.pick v i)
  get v i := by
    have hv : w.owner (w.pick v i) = v := (Classical.choose_spec (w.exists_pick v i)).2.1
    have h := w.atSlot (w.pick v i) (Classical.choose_spec (w.exists_pick v i)).1
    rwa [hv] at h
  tag v i := w.idx (prev w.last (w.pick v i))

def visit (i : Nat) : w.layout.Cell := ⟨w.owner i,w.idx i⟩

theorem pin_exists (i : Nat) (hi : i ≤ w.last) :
    ∃ e : w.layout.Pin, (w.layout.expand.slots (w.visit i))[i]? = some e ∧
      w.layout.expand.src e = w.visit (prev w.last i) ∧
      w.layout.port e.1 e.2 = w.port i := by
  have active : w.used (w.owner i) := ⟨i,hi,rfl⟩
  let j : Fin (w.count (w.owner i)) := ⟨i,by simp [count,active]; omega⟩
  have eq : w.pick (w.owner i) j = i :=
    (Classical.choose_spec (w.exists_pick _ j)).2.2 rfl
  refine ⟨⟨w.owner i,j⟩,get (fun a => (⟨w.owner i,a⟩ : w.layout.Pin)) j,?_,?_⟩
  · change (⟨G.src (w.port (w.pick (w.owner i) j)),
      w.idx (prev w.last (w.pick (w.owner i) j))⟩ : w.layout.Cell) = _
    rw [eq,w.link i hi]
    rfl
  · exact congrArg w.port eq

end Tour
end TLCA12.Offset.Fold
