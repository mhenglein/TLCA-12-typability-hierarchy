import TLCA12.PairSplitOrbit

/-! Transport the terms by a uniform power. A common positive advance
on the right of the links eliminates the supplier substitution. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

variable {d m : Nat}

def Jump (r : Nat) (s : KSub K K) (P Q : Con K .star) (n d : Nat) :=
  Ranked r [steps s n P] (.var 0) (steps s (n+d) Q)

theorem Jump.shift (h : Jump r s P Q n d) (hs : KSub.Fits r s) (l : n ≤ m) :
    Jump r s P Q m d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold Jump
  rw [show n+k+d = n+d+k by omega,steps_add s n k,steps_add s (n+d) k]
  exact actSteps h hs k

def Link (G : Diagram V E X) (r : Nat) (s t : KSub K K)
    (A : V → Con K .star) (B : E → Con K .star) (e : E) (n d : Nat) :=
  Jump r s ((A (G.src e)).sub s) ((B e).sub t) n d

theorem one (g : Common G p r s t A B) (c : Commute s t) (pos : 0 < d)
    (h : ∀ e, Link G r s t A B e n d) : One G p r := by
  cases d with
  | zero => omega
  | succ d =>
    let u : KSub K K := fun ⦃_⦄ x => (power s d x).sub t
    let l := power s (n+1)
    have f : KSub.Fits r l := powerFit g.first _
    refine ⟨K,u,fun v => (A v).sub l,fun e => (B e).sub l,
      g.bounded,fun ⦃_⦄ _ h => h,(powerFit g.first d).comp g.second,
      fun _ => (g.out _).sub f,fun _ => (g.input _).sub f,?_,?_⟩
    · intro v m hm
      simpa only [List.map_map,Function.comp_def] using (g.term v m hm).sub _ f
    · intro e
      have pre : steps s n ((A (G.src e)).sub s) = (A (G.src e)).sub l := by
        unfold l
        rw [powerEq,show n+1 = 1+n by omega,steps_add]
        rfl
      have use : Jump r s ((A (G.src e)).sub s) ((B e).sub t) n (d+1) := h e
      unfold Jump at use
      rw [pre] at use
      rw [Con.sub_id]
      apply use.conv _ (((g.input e).sub f).sub ((powerFit g.first d).comp g.second))
      apply (step_comm c _ _).trans
      rw [show n+(d+1) = n+1+d by omega,steps_add,← powerEq,← powerEq,
        Con.sub_sub _ (power s d) t]
      exact .refl _

end TLCA12.Offset.PairSplit
