import TLCA12.PairShapeBalance

/-! The action is existential. State the comparison without requiring
a specific alphabet or a choice of particular generators. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {X E V : Type} {r m n : Nat} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet X} {K : List Kind} {s t : KSub K K}

structure Common (G : Diagram V E X) (p : V → Option Tm) (r : Nat) (s t : KSub K K)
    (A : V → Con K .star) (B : E → Con K .star) : Prop where
  bounded : Bounded r K
  first : KSub.Fits r s
  second : KSub.Fits r t
  out : ∀ v, (A v).Fits r
  input : ∀ e, (B e).Fits r
  term : ∀ v a, p v = some a → Ranked r ((G.slots v).map B) a (A v)
  edge : ∀ e, Ranked r [((A (G.src e)).sub s)] (.var 0) ((B e).sub t)

def Two (G : Diagram V E X) (p : V → Option Tm) (r : Nat) :=
  ∃ (K : List Kind) (s t : KSub K K), ∃ A B, Common G p r s t A B ∧ Commute s t

def One (G : Diagram V E X) (p : V → Option Tm) (r : Nat) :=
  ∃ (K : List Kind) (t : KSub K K), ∃ A B, Common G p r KSub.identity t A B

def Difference (G : Diagram V E X) (f : X → Option Bool) (m n : Nat) :=
  ∀ e, count f false (G.give e) = m + count f false (G.take e) ∧
    count f true (G.take e) = n + count f true (G.give e)

theorem fromCounts {f : X → Option Bool} {A : V → Con K .star} {B : E → Con K .star}
    (D : Alphabet X) (h : Common G p r s t A B) (c : Commute s t)
    (diff : Difference G f m n) (m0 : m = 0 → s = KSub.identity)
    (n0 : n = 0 → t = KSub.identity) : At D r G p := by
  obtain ⟨L,ρ,u,v,_,hu,hv,comm,lift₁,lift₂⟩ :=
    roots h.bounded (m-1) (n-1) h.first h.second c
  have left (T : Con K .star) : steps u m (T.ren ρ) = (T.sub s).ren ρ := by
    cases m with
    | zero => rw [m0 rfl,Con.sub_id]; rfl
    | succ k => exact lift₁ T
  have right (T : Con K .star) : steps v n (T.ren ρ) = (T.sub t).ren ρ := by
    cases n with
    | zero => rw [n0 rfl,Con.sub_id]; rfl
    | succ k => exact lift₂ T
  refine ⟨L,action D f hu hv comm,fun z => (A z).ren ρ,fun e => (B e).ren ρ,
    fun z => (h.out z).ren _,fun e => (h.input e).ren _,?_,?_⟩
  · intro z a ha
    simpa only [List.map_map,Function.comp_def] using (h.term z a ha).ren ρ
  · intro e
    apply balance D f hu hv comm (diff e).1 (diff e).2 ((h.out _).ren _) ((h.input e).ren _)
    rw [left,right]
    exact (h.edge e).ren ρ

theorem two (D : Alphabet X) {f : X → Option Bool} (diff : Difference G f (m+1) (n+1))
    (h : Two G p r) : At D r G p := by
  obtain ⟨K,s,t,A,B,typed,c⟩ := h
  exact fromCounts D typed c diff (by simp) (by simp)

theorem one (D : Alphabet X) {f : X → Option Bool} (diff : Difference G f 0 (n+1))
    (h : One G p r) : At D r G p := by
  obtain ⟨K,t,A,B,typed⟩ := h
  have c : Commute KSub.identity t := by
    intro T
    simp only [Con.sub_id]
    exact .refl _
  exact fromCounts D typed c diff (fun _ => rfl) (by simp)

end TLCA12.Offset.PairShape
