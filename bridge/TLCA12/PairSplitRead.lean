import TLCA12.PairSplitOrbit

/-! The client at time n+1 may read any declaration supplying the
supplier at time n. Times may vary freely from one occurrence to the next. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

theorem useAt (g : Common G p r s t A B) (c : Commute s t)
    (h : Supplies r (decl t (A (G.src e)) i) (decl t (A (G.src e)) n)) :
    Ranked r [(decl t (A (G.src e)) i).ren (fromEmpty K)] (.var 0) (steps t (n+1) (B e)) := by
  have typed := actSteps (g.edge e) g.second n
  have pre := eliminate g.bounded (P := steps t n (A (G.src e))) (h.ren (fromEmpty K)) s g.first
  have eq := step_comm (s := t) (t := s) (fun P => (c P).symm) n (A (G.src e))
  have post : steps t n ((B e).sub t) = steps t (n+1) (B e) := by
    rw [show n+1 = 1+n by omega,steps_add]
    rfl
  rw [post] at typed
  apply changeInput _ typed
  exact pre.conv eq.symm (steps_fit g.second ((g.out _).sub g.first) n)

def Timed (G : Diagram V E X) (r : Nat) (t : KSub K K)
    (A : V → Con K .star) (k : V → Nat) :=
  ∀ v e, e ∈ G.slots v →
    Supplies r (decl t (A (G.src e)) (k (G.src e)+1)) (decl t (A (G.src e)) (k v))

theorem ordinary (g : Common G p r s t A B) (c : Commute s t) {k : V → Nat}
    (ok : Timed G r t A k) :
    ∀ v, Node r G.d p (fun u => decl t (A u) (k u+1)) v := by
  intro v
  refine ⟨fits g.bounded g.second (g.out v) _,?_⟩
  intro x hx
  apply bindAll g.bounded
  have localTyping := (g.term _ _ hx).sub _ (powerFit g.second (k v+1))
  simp only [List.map_map,Function.comp_def,powerEq] at localTyping
  rw [← Tm.sub_id x]
  apply localTyping.cut
  intro i T look _
  rw [List.getElem?_map] at look
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp look
  apply (useAt g c (ok v e (List.mem_of_getElem? he))).rename (fun _ => i)
  intro j Y hy
  cases j with
  | zero => simpa [Diagram.d,he] using hy
  | succ j => simp at hy

end TLCA12.Offset.PairSplit
