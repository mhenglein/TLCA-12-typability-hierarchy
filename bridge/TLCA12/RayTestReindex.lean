import TLCA12.RayTestTrim

/-! In a given typing, keep just the ports used in the terms.
Transport terms and typings between the two lists of slots. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable {R : V → E → Prop} {m : V → Option Tm} {ρ : V → Nat → Nat}

def inflate (ρ : V → Nat → Nat) (q : V → Option Tm) (v : V) :=
  (q v).map (Tm.ren (ρ v))

theorem Pick.recover (l : Pick G (Used G m) ρ) (a : At D i G m) :
    ∃ q, At D i (trim G (Used G m)) q ∧ inflate ρ q = m := by
  obtain ⟨K,S,A,B,h⟩ := a
  have one (v) : ∃ z : Option Tm, z.map (Tm.ren (ρ v)) = m v := by
    cases eq : m v with
    | none => exact ⟨none,rfl⟩
    | some t =>
      have cover (j) (y : Mentions t j) : ∃ k, ρ v k = j := by
        have len := inScope (h.term v t eq) j y
        rw [List.length_map] at len
        have get := List.getElem?_eq_getElem len
        exact l.keep v j _ get ⟨_,j,eq,y,get⟩
      obtain ⟨s,e⟩ := compress t cover
      exact ⟨some s,congrArg some e⟩
  obtain ⟨q,b⟩ := Classical.axiomOfChoice one
  refine ⟨q,⟨K,S,A,B,h.out,h.input,?_,h.edge⟩,funext b⟩
  intro v t eq
  have term := h.term v (t.ren (ρ v)) (by rw [← b v,eq]; rfl)
  exact Ranked.unrename _ term (fun j _ g => (l.lookup B v j).symm.trans g)

theorem Pick.inflateOrder (l : Pick G R ρ) (o : AtOrder i (trim G R).d m) :
    AtOrder i G.d (inflate ρ m) := by
  obtain ⟨K,A,h⟩ := o
  refine ⟨K,A,fun v => ⟨(h v).1,?_⟩⟩
  intro t eq
  obtain ⟨s,b,rfl⟩ := Option.map_eq_some_iff.mp eq
  apply ((h v).2 s b).rename
  intro j _ g
  simp only [Diagram.d,List.map_map] at g ⊢
  exact (l.lookup (A ∘ G.src) v j).trans g

theorem byUse (o : Schedulable D (trim G (Used G m))) (a : At D i G m) :
    AtOrder i G.d m := by
  obtain ⟨_,l⟩ := pick G (Used G m)
  obtain ⟨q,b,eq⟩ := l.recover a
  exact eq ▸ l.inflateOrder ((Offset.iff_order o).mp b)

variable {z : V → Tm}

theorem Pick.inflateLiteral (l : Pick G R ρ)
    (a : Dual.Literal D i (trim G R) (fun v => some (z v))) :
    Dual.Literal D i G (fun v => some ((z v).ren (ρ v))) := by
  obtain ⟨K,S,A,B,out,inp,h,eq⟩ := a
  refine ⟨K,S,A,B,out,inp,?_,eq⟩
  intro v t b
  cases b
  exact (h v _ rfl).rename _ (fun j _ g => (l.lookup B v j).trans g)

theorem Pick.reflect (l : Pick G R ρ)
    (o : Unbounded G.d (fun v => some ((z v).ren (ρ v)))) :
    Unbounded (trim G R).d (fun v => some (z v)) := by
  obtain ⟨K,A,h⟩ := o
  refine ⟨K,A,?_⟩
  intro v t b
  cases b
  obtain ⟨r,h⟩ := (h v _ rfl).finite_order
  apply Ranked.omega
  apply Ranked.unrename _ h
  intro j _ g
  simp only [Diagram.d,List.map_map] at g ⊢
  exact (l.lookup (A ∘ G.src) v j).symm.trans g

theorem Pick.support (l : Pick G R ρ) (z : V → Tm) :
    ∀ v e, Used G (fun v => some ((z v).ren (ρ v))) v e → R v e := by
  rintro v e ⟨t,i,eq,a,b⟩
  cases eq
  obtain ⟨j,rfl⟩ := range a
  rw [l.get] at b
  exact (slot.mp (List.mem_of_getElem? b)).2

end TLCA12.Offset.RayTest
