import TLCA12.RayTestMention

/-! Filter lists of slots at their clients. All port equations,
including those without remaining clients, are retained. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

open scoped Classical

def Used (G : Diagram V E X) (m : V → Option Tm) (v : V) (e : E) :=
  ∃ t i, m v = some t ∧ Mentions t i ∧ (G.slots v)[i]? = some e

noncomputable def trim (G : Diagram V E X) (R : V → E → Prop) : Diagram V E X :=
  {G with slots := fun v => (G.slots v).filter (fun e => decide (R v e))}

variable {R : V → E → Prop} {m : V → Option Tm}

theorem slot : e ∈ (trim G R).slots v ↔ e ∈ G.slots v ∧ R v e := by
  simp [trim]

def Sparse (G : Diagram V E X) (m : V → Option Tm) :=
  Few (trim G (Used G m))

theorem sparse (few : Few (trim G R)) (used : ∀ v e, Used G m v e → R v e) :
    Sparse G m := by
  intro v
  obtain ⟨ws,c⟩ := few v
  have incl (u : V) (e : E) (a : Inputs (trim G (Used G m)) u e) :
      Inputs (trim G R) u e :=
    slot.mpr ⟨(slot.mp a).1,used u e (slot.mp a).2⟩
  refine ⟨ws,?_⟩
  rintro u p ⟨e,f,a,b,ne⟩
  apply c u _ ⟨e,f,incl u e a,incl u f b,ne⟩
  clear a b
  induction p with
  | here => exact .here
  | step _ r ih => exact Up.step ih (incl _ _ r)

private theorem positions (xs : List E) (P : E → Bool) :
    ∃ ρ : Nat → Nat, (∀ i, xs[ρ i]? = (xs.filter P)[i]?) ∧
      ∀ i e, xs[i]? = some e → P e → ∃ j, ρ j = i := by
  induction xs with
  | nil => exact ⟨id,by simp,by simp⟩
  | cons e xs ih =>
    obtain ⟨ρ,c,a⟩ := ih
    rw [List.filter_cons]
    split
    next yes =>
      refine ⟨Tm.up ρ,?_,?_⟩
      · rintro (_|i)
        · rfl
        · exact c i
      · rintro (_|i) f h g
        · exact ⟨0,rfl⟩
        obtain ⟨j,k⟩ := a i f h g
        exact ⟨j+1,congrArg Nat.succ k⟩
    next no =>
      refine ⟨fun i => ρ i + 1,c,?_⟩
      rintro (_|i) f h g
      · cases h
        exact False.elim (no g)
      obtain ⟨j,k⟩ := a i f h g
      exact ⟨j,congrArg Nat.succ k⟩

structure Pick (G : Diagram V E X) (R : V → E → Prop) (ρ : V → Nat → Nat) : Prop where
  get : ∀ v i, (G.slots v)[ρ v i]? = ((trim G R).slots v)[i]?
  keep : ∀ v i e, (G.slots v)[i]? = some e → R v e → ∃ j, ρ v j = i

theorem pick (G : Diagram V E X) (R : V → E → Prop) : ∃ ρ, Pick G R ρ := by
  obtain ⟨ρ,c⟩ := Classical.axiomOfChoice (fun v =>
    positions (G.slots v) (fun e => decide (R v e)))
  exact ⟨ρ,fun v => (c v).1,fun v i e a b => (c v).2 i e a (decide_eq_true b)⟩

theorem Pick.lookup {ρ : V → Nat → Nat} (l : Pick G R ρ) {K}
    (B : E → Con K .star) (v : V) (i : Nat) :
    ((G.slots v).map B)[ρ v i]? = (((trim G R).slots v).map B)[i]? := by
  simp only [List.getElem?_map,l.get]

end TLCA12.Offset.RayTest
