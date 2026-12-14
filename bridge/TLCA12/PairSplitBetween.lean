import TLCA12.PairSplitSynchronize

/-! Compare each port through any intermediate open type. The list of
permitted intermediate types need only be finite, even for an infinite graph. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

variable {d : Nat} {T : Con K .star}

def Between (r : Nat) (P T Q : Con K .star) :=
  Ranked r [P] (.var 0) T ∧ Ranked r [T] (.var 0) Q

theorem Between.jump (h : Between r P T Q) (hs : KSub.Fits r s) (a : Jump r s T T n d) :
    Jump r s P Q n d :=
  changeInput (actSteps h.1 hs n) (changeInput a (actSteps h.2 hs (n+d)))

theorem finiteTypes (g : Common G p r s t A B) (c : Commute s t)
    (ts : List (Con K .star)) (adv : ∀ T ∈ ts, Advances r s T)
    (via : ∀ e, ∃ T ∈ ts, Between r ((A (G.src e)).sub s) T ((B e).sub t)) :
    One G p r := by
  obtain ⟨n,d,pos,all⟩ := common g.first ts adv
  apply PairSplit.one g c (n := n) pos
  intro e
  obtain ⟨T,m,h⟩ := via e
  exact h.jump g.first (all T m)

def Blocked (r : Nat) (s : KSub K K) (P Q : Con K .star) :=
  ∀ T, Between r P T Q → ¬ Advances r s T

theorem badPort (g : Common G p r s t A B) (c : Commute s t)
    (fin : FiniteGraph V ∨ FiniteGraph E) (no : ¬ One G p r) :
    ∃ e, Blocked r s ((A (G.src e)).sub s) ((B e).sub t) := by
  apply Classical.byContradiction
  intro fail
  have pick (e) : ∃ T, Between r ((A (G.src e)).sub s) T ((B e).sub t) ∧ Advances r s T := by
    apply Classical.byContradiction
    intro h
    exact fail ⟨e,fun T m a => h ⟨T,m,a⟩⟩
  obtain ⟨j,h⟩ := Classical.axiomOfChoice pick
  obtain ⟨xs,f,all,src,g'⟩ := restrictPorts g fin
  apply no
  apply finiteTypes g' c (xs.map j)
  · intro _ m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    exact (h e).2
  · intro e
    have a := (h (f e)).1
    rw [src] at a
    exact ⟨j (f e),List.mem_map.mpr ⟨_,all e,rfl⟩,a⟩

end TLCA12.Offset.PairSplit
