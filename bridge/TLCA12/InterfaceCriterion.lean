import TLCA12.InterfaceProfile
import TLCA12.Network

/-!
Prescribe an arbitrary partial assignment of arrow shapes. The feedback
vertex condition exactly characterizes a uniform finite order bound.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {V : Type} {d : V → List V} {p : V → Option Tm} {S : V → Option Shape}
  {r : Nat} {K : List Kind} {A : V → Con K .star}

def Respects (S : V → Option Shape) (A : V → Con K .star) :=
  ∀ v s, S v = some s → Matches (A v) s

def Possible (S : V → Option Shape) (d : V → List V) (p : V → Option Tm) :=
  ∃ (K : List Kind) (A : V → Con K .star), Respects S A ∧ Solves d p A

def Bounded (r : Nat) (S : V → Option Shape) (d : V → List V) (p : V → Option Tm) :=
  ∃ (K : List Kind) (A : V → Con K .star), Respects S A ∧ ∀ v, Node r d p A v

def residual (d : V → List V) (S : V → Option Shape) (v : V) :=
  (d v).filter (fun u => (S u).isNone)

theorem Bounded.possible (h : Bounded r S d p) : Possible S d p := by
  obtain ⟨K,A,hs,hA⟩ := h
  exact ⟨K,A,hs,fun v t e => ((hA v).2 t e).omega⟩

theorem Bounded.forget (h : Bounded r S d p) : AtOrder r d p := by
  obtain ⟨K,A,_,hA⟩ := h
  exact ⟨K,A,hA⟩

theorem Bounded.mono {i : Nat} (h : Bounded r S d p) (le : r ≤ i) : Bounded i S d p := by
  obtain ⟨K,A,hs,hA⟩ := h
  exact ⟨K,A,hs,fun v => ⟨(hA v).1.mono le, fun t e => ((hA v).2 t e).mono le⟩⟩

theorem keep (fin : FiniteGraph V) (dag : Acyclic (residual d S)) (src : Possible S d p) :
    ∃ B, BinarySolution d p B ∧ Respects S (fun v => Target.read Target.singletonNames (B v)) := by
  obtain ⟨K,A,hs,hA⟩ := src
  have cut : ∀ v u, u ∈ d v → u ∈ residual d S v ∨ Rigid (forms (model.baseEnv K) A u) := by
    intro v u hu
    cases e : S u with
    | none => exact .inl (List.mem_filter.mpr ⟨hu,by simp [e]⟩)
    | some s => exact .inr (hs _ _ e).rigid
  obtain ⟨T,obs,hT⟩ := observeNetwork fin hA (model.baseOk K) dag cut
  obtain ⟨b,hb⟩ := truncate fin hT
  refine ⟨_,hb b (Nat.le_refl _),?_⟩
  intro v s e
  obtain ⟨x,n,eq⟩ := obs v
  obtain ⟨Y,hY,indep⟩ := (hs v s e).observe
  dsimp only
  rw [← eq,forms,indep]
  exact hY.matches b

theorem descend (fin : FiniteGraph V) (dag : Acyclic (residual d S))
    (src : Possible S d p) : Bounded 1 S d p := by
  obtain ⟨B,sol,hs⟩ := keep fin dag src
  refine ⟨[.star],_,hs,fun v => ⟨Target.read_fits ..,?_⟩⟩
  intro t ht
  simpa only [List.map_map, Function.comp_def] using
    (sol.2 v t ht).has.toRanked Target.singletonNames

/-- Delete the branches that stop at prescribed sinks. All surviving
parents are already unmarked, including the predecessor of the root. -/
theorem route (cyc : ¬ Acyclic (residual d S)) :
    ∃ c : Circuit d, ∀ v, c.live v → S v = none := by
  obtain ⟨c⟩ := circuit cyc
  have parent (v) (hv : c.live v) : c.parent v ∈ d v ∧ S (c.parent v) = none := by
    simpa [residual] using (c.link v hv).1
  have root : S c.root = none :=
    c.propagate (fun v => S v = none → S c.root = none) (fun h => h)
      (fun v hv _ ih _ => ih (parent v hv).2)
      _ (c.link _ c.start).2 (parent _ c.start).2
  exact ⟨⟨c.root,fun v => c.live v ∧ S v = none,c.parent,c.level,⟨c.start,root⟩,
    fun v h => ⟨(parent v h.1).1,(c.link v h.1).2,(parent v h.1).2⟩,
    fun v h => c.down v h.1⟩,fun _ hv => hv.2⟩

def Shape.fill (x : KVar K .star) : Shape → Con K .star
  | .leaf => .var x
  | .arrow s t => .arr (s.fill x) (t.fill x)

theorem Shape.fill_ok (s : Shape) (x : KVar K .star) : Matches (s.fill x) s := by
  induction s with
  | leaf => exact variableMatches x
  | arrow s t ih jh => exact .arr ih jh

theorem Shape.fill_fits (s : Shape) (x : KVar K .star) (i : Nat) : (s.fill x).Fits i := by
  induction s with
  | leaf => exact Nat.zero_le _
  | arrow s t ih jh => exact ⟨ih,jh⟩

section Lower
variable [DecidableEq V] (c : Circuit d) [DecidablePred c.live]
  {b : Tm} {T : V → Con K .star}

/-- A routed definition reads just its chosen input. Change any of the
other declarations while preserving this single input. -/
private theorem reuse {v : V} (hv : c.live v) (same : T (c.parent v) = A (c.parent v))
    (h : Ranked r ((d v).map A) (c.label b v) (A v)) :
    Ranked r ((d v).map T) (c.label b v) (A v) := by
  rw [Circuit.label,ite_eq_left hv] at h ⊢
  have ready : ∀ u ∈ [c.parent v], u ∈ d v := by simpa using (c.link v hv).1
  have small := Ranked.unrename (Δ := [c.parent v].map A)
    (slots [c.parent v] (d v)) h (fun i _ hi => (lookup A ready i).symm.trans hi)
  have e : [c.parent v].map A = [c.parent v].map T := by simp [same]
  rw [e] at small
  exact small.rename _ (fun i _ hi => (lookup T ready i).trans hi)

def partialLabel (b : Tm) (v : V) : Option Tm :=
  if c.live v then some (c.label b v) else none

theorem extend (free : ∀ v, c.live v → S v = none) (h : EndAt r (.lam b)) :
    Bounded r S d (partialLabel c b) := by
  obtain ⟨K,a,hb⟩ := h
  let A (v) := if c.live v then a.ren (KRen.wk (j := .star)) else
    ((S v).getD .leaf).fill (K := .star::K) .top
  have ht := hb.wk .star
  rw [Con.ren] at ht
  refine ⟨_,A,?_,?_⟩
  · intro v s e
    have off : ¬ c.live v := fun hv => by rw [free v hv] at e; contradiction
    simp only [A,ite_eq_right off,e,Option.getD_some]
    exact Shape.fill_ok ..
  intro v
  by_cases hv : c.live v
  · have hv' : A v = a.ren KRen.wk := ite_eq_left hv
    have hu : A (c.parent v) = a.ren KRen.wk := ite_eq_left (c.link v hv).2
    rw [Node,hv']
    refine ⟨ht.fits.1,?_⟩
    intro t e
    rw [partialLabel,ite_eq_left hv] at e
    cases e
    rw [Circuit.label,ite_eq_left hv]
    have small : Ranked r ([c.parent v].map A)
        (if v = c.root then b else .var 0) (a.ren KRen.wk) := by
      rw [List.map_cons,hu]
      split
      · exact ht.inv_lam
      · exact .var rfl ht.fits.1
    have ready : ∀ u ∈ [c.parent v], u ∈ d v := by simpa using (c.link v hv).1
    exact small.rename _ (fun i _ hi => (lookup A ready i).trans hi)
  · refine ⟨?_,by simp [partialLabel,hv]⟩
    rw [show A v = _ from ite_eq_right hv]
    exact Shape.fill_fits ..

theorem recover (h : AtOrder r d (partialLabel c b)) : EndAt r (.lam b) := by
  obtain ⟨K,A,hA⟩ := h
  let T (v) := if c.live v then A v else (A c.root).arr (A c.root)
  apply c.backward
  refine ⟨K,T,fun v => ?_⟩
  by_cases hv : c.live v
  · have tv : T v = A v := ite_eq_left hv
    rw [Node,tv]
    refine ⟨(hA v).1,?_⟩
    intro t e
    cases e
    exact reuse c hv (ite_eq_left (c.link v hv).2) ((hA v).2 _ (by simp [partialLabel,hv]))
  · have tv : T v = (A c.root).arr (A c.root) := ite_eq_right hv
    rw [Node,tv]
    have hf := (hA c.root).1
    refine ⟨⟨hf,hf⟩,?_⟩
    intro t e
    cases e
    rw [Circuit.label,ite_eq_right hv]
    exact .lam (.var rfl hf) hf

end Lower

def Normal (p : V → Option Tm) := ∀ v t, p v = some t → t.Normal

/-- The very same normal labelling has the same least order with or
without the shape demands. Unused and marked vertices may be external. -/
theorem strict (cyc : ¬ Acyclic (residual d S)) (r : Nat) :
    ∃ p, Normal p ∧ Bounded (r+1) S d p ∧ ∀ i, AtOrder i d p → r < i := by
  classical
  obtain ⟨c,free⟩ := route cyc
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness r = .lam b := ⟨_,rfl⟩
  have norm := Tm.witness_normal r
  rw [hb] at norm
  refine ⟨partialLabel c b,?_,extend c free ?_,?_⟩
  · intro v t e
    unfold partialLabel at e
    split at e
    · cases e
      exact c.normal (b := b) norm v
    · contradiction
  · rw [← hb]
    exact (witness_exact_order r _).mpr (Nat.lt_succ_self _)
  · intro i h
    have he := recover c h
    rw [← hb] at he
    exact (witness_exact_order r _).mp he

/-- The positive direction preserves the prescription. The negative
direction holds even if the target may discard it entirely. -/
theorem criterion (fin : FiniteGraph V) (hr : 1 ≤ r) :
    (∀ p, Possible S d p → Bounded r S d p) ↔ Acyclic (residual d S) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro cyc
    obtain ⟨p,_,src,low⟩ := strict cyc r
    exact Nat.lt_irrefl _ (low r (h p src.possible).forget)
  · intro dag p src
    exact (descend fin dag src).mono hr

end TLCA12.Interface
