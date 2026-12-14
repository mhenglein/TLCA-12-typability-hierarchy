import TLCA12.PairSplitBetween
import TLCA12.PairSplitMinimum

/-! Failure of receiving-only retyping forces one port to have no
forward variable comparison along either open orbit or any intermediate one. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

theorem Advances.sub (a : Advances r s P) (c : Commute s t)
    (hs : KSub.Fits r s) (ht : KSub.Fits r t) (hp : P.Fits r) :
    Advances r s (P.sub t) := by
  obtain ⟨n,d,pos,h⟩ := a
  refine ⟨n,d,pos,?_⟩
  unfold Jump at *
  exact compare (steps_fit hs (hp.sub ht) _) (steps_fit hs (hp.sub ht) _)
    ((steps_fit hs hp _).sub ht) (h.sub t ht) (step_comm c _ _) (step_comm c _ _)

theorem obstructionOne (g : Common G p r s t A B) (c : Commute s t)
    (fin : FiniteGraph V ∨ FiniteGraph E) (no : ¬ One G p r) :
    ∃ e, ¬ Advances r s (A (G.src e)) ∧ ¬ Advances r s (B e) ∧
         Blocked r s ((A (G.src e)).sub s) ((B e).sub t) := by
  obtain ⟨e,h⟩ := badPort g c fin no
  have same : Commute s s := fun _ => .refl _
  refine ⟨e,?_,?_,h⟩
  · intro a
    exact h _ ⟨.var rfl ((g.out _).sub g.first),g.edge e⟩
      (a.sub same g.first g.first (g.out _))
  · intro a
    exact h _ ⟨g.edge e,.var rfl ((g.input _).sub g.second)⟩
      (a.sub c g.first g.second (g.input _))

theorem one_iff (fin : FiniteGraph V ∨ FiniteGraph E) :
    One G p r ↔ ∃ (K : List Kind) (s t : KSub K K), ∃ A B,
      Common G p r s t A B ∧ Commute s t ∧
      ∀ e, ∃ T, Between r ((A (G.src e)).sub s) T ((B e).sub t) ∧ Advances r s T := by
  constructor
  · rintro ⟨K,t,A,B,g⟩
    refine ⟨K,KSub.identity,t,A,B,g,?_,?_⟩
    · intro P
      simp only [Con.sub_id]
      exact .refl _
    · intro e
      refine ⟨_,⟨g.edge e,.var rfl (g.edge e).fits⟩,0,1,Nat.zero_lt_one,?_⟩
      unfold Jump
      simp only [steps,Con.sub_id]
      exact .var rfl (g.edge e).fits
  · rintro ⟨K,s,t,A,B,g,c,h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨e,b⟩ := badPort g c fin no
    obtain ⟨T,l,a⟩ := h e
    exact b T l a

end TLCA12.Offset.PairSplit
