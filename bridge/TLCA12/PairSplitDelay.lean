import TLCA12.PairSplitPath

/-! Off a chosen set use the closed identity type. On that set each
term returns its selected input underneath a single abstraction. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

private abbrev Env := [Kind.star]
private def atom : Con Env .star := .var .top

private def grow : KSub Env Env
  | _, .top => .arr atom atom
  | _, .old x => nomatch x

def Select (G : Diagram V E X) (U : V → Prop) (m : V → Tm) :=
  ∀ v, (U v → ∃ e i, (G.slots v)[i]? = some e ∧ U (G.src e) ∧
                       m v = .lam (.var (i+1))) ∧
       (¬ U v → m v = Network.identity)

variable {U : V → Prop} {m : V → Tm}

theorem solution (route : RouteSet G S U) (sel : Select G U m) (r : Nat) :
    Marked G (fun v => some (m v)) r S := by
  classical
  let A (v) := if U v then Con.arr atom atom else Fan.name Env
  let B (e) := if U (G.src e) then atom else Fan.name Env
  have b : Bounded r Env := by
    intro j hj
    obtain rfl : j = .star := by simpa [Env] using hj
    exact Nat.zero_le _
  have hx : atom.Fits r := Nat.zero_le _
  have out (v) : (A v).Fits r := by unfold A; split; exact ⟨hx,hx⟩; exact Fan.good _ _
  have inp (e) : (B e).Fits r := by unfold B; split; exact hx; exact Fan.good _ _
  refine ⟨Env,KSub.identity,grow,A,B,⟨b,fun ⦃_⦄ _ h => h,?_,out,inp,?_,?_⟩,?_,?_⟩
  · intro j x _
    cases x with
    | top => exact ⟨hx,hx⟩
    | old x => cases x
  · intro v x he
    cases he
    by_cases live : U v
    · obtain ⟨e,i,slot,u,eq⟩ := (sel v).1 live
      rw [eq,show A v = .arr atom atom from ite_eq_left live]
      exact .lam (.var (by simp [slot,B,u]) hx) hx
    · rw [(sel v).2 live,show A v = Fan.name Env from ite_eq_right live]
      exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  · intro e
    rw [Con.sub_id]
    by_cases live : U (G.src e)
    · simp only [A,B,ite_eq_left live]
      exact .var rfl ⟨hx,hx⟩
    · simp only [A,B,ite_eq_right live]
      exact .var rfl (Fan.good _ _)
  · intro T
    simp only [Con.sub_id]
    exact .refl _
  · intro v mark
    have off : ¬ U v := fun live => (route.2 v live).1 mark
    have fix (n : Nat) : steps grow n (A v) = Fan.name Env := by
      induction n with
      | zero => exact ite_eq_right off
      | succ n ih => rw [steps,ih]; rfl
    refine ⟨0,fun j _ => ?_⟩
    rw [decl,decl,fix,fix]
    exact .var rfl (close_fits b (Fan.good _ _))

end TLCA12.Offset.PairSplit
