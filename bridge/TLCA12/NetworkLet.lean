import TLCA12.NetworkGraph
import FomegaCollapse

/-!
One declaration per vertex, used by every outgoing edge. Quantifiers at
uses remain unrestricted within the chosen constructor order.
-/
namespace TLCA12.Network
open FomegaCollapse

variable {V : Type} {K : List Kind} {r : Nat} {d : V → List V} {p : V → Option Tm}
  {past todo : List V}

/-- A missing definition is an external input. All types live in one kind context. -/
def Solves (d : V → List V) (p : V → Option Tm) (A : V → Con K .star) :=
  ∀ v t, p v = some t → Omega ((d v).map A) t (A v)

def Unbounded (d : V → List V) (p : V → Option Tm) :=
  ∃ (K : List Kind) (A : V → Con K .star), Solves d p A

def Node (r : Nat) (d : V → List V) (p : V → Option Tm) (A : V → Con K .star) (v : V) :=
  (A v).Fits r ∧ ∀ t, p v = some t → Ranked r ((d v).map A) t (A v)

def AtOrder (r : Nat) (d : V → List V) (p : V → Option Tm) :=
  ∃ (K : List Kind) (A : V → Con K .star), ∀ v, Node r d p A v

theorem AtOrder.omega (h : AtOrder r d p) : Unbounded d p := by
  obtain ⟨K,A,h⟩ := h
  exact ⟨K,A,fun v t e => ((h v).2 t e).omega⟩

theorem AtOrder.mono {i : Nat} (h : AtOrder r d p) (le : r ≤ i) : AtOrder i d p := by
  obtain ⟨K,A,h⟩ := h
  exact ⟨K,A,fun v => ⟨(h v).1.mono le, fun t e => ((h v).2 t e).mono le⟩⟩

def identity : Tm := .lam (.var 0)

section Compiler
variable [DecidableEq V]

/-- Use an out-of-scope index for every out-of-scope slot.
Otherwise two identical names intentionally map to the same binder. -/
def slots (inputs past : List V) (i : Nat) : Nat :=
  match inputs[i]? with
  | none => past.length
  | some u => past.idxOf u

theorem lookup (A : V → Con K .star) {inputs : List V}
    (ready : ∀ u ∈ inputs, u ∈ past) (i : Nat) :
    (past.map A)[slots inputs past i]? = (inputs.map A)[i]? := by
  simp only [List.getElem?_map, slots]
  cases e : inputs[i]? with
  | none => simp
  | some u =>
    have hu := List.idxOf_lt_length_iff.mpr (ready u (List.mem_of_getElem? e))
    simp [List.getElem?_eq_getElem hu, List.getElem_idxOf hu]

/-- The list is in evaluation order. The stack is in de Bruijn order. -/
def assemble (d : V → List V) (p : V → Option Tm) : List V → List V → Tm
  | _, [] => identity
  | past, v :: todo =>
    let k := Tm.lam (assemble d p (v :: past) todo)
    match p v with
    | none => k
    | some t => .ap k (t.ren (slots (d v) past))

theorem compileOmega {A : V → Con K .star} (h : Solves d p A) (plan : Plan d past todo) :
    ∃ B, Omega (past.map A) (assemble d p past todo) B := by
  induction todo generalizing past with
  | nil => exact ⟨_, .lam (a := Con.dummy K .star) (.var rfl)⟩
  | cons v todo ih =>
    obtain ⟨_,ready,next⟩ := plan
    obtain ⟨B,hb⟩ := ih next
    have hf := Omega.lam (a := A v) (Γ := past.map A) hb
    simp only [assemble]
    cases hv : p v with
    | none => exact ⟨_,hf⟩
    | some t =>
      obtain ⟨_,ht⟩ := (h v t hv).finite_order
      exact ⟨_,.ap hf (ht.rename _ (fun i _ hi => (lookup A ready i).trans hi)).omega⟩

theorem compileRanked {A : V → Con K .star} (h : ∀ v, Node r d p A v)
    (plan : Plan d past todo) : ∃ B, Ranked r (past.map A) (assemble d p past todo) B := by
  induction todo generalizing past with
  | nil =>
    have ha := Con.dummy_fits K (r := r) (k := .star) (Nat.zero_le _)
    exact ⟨_,.lam (.var rfl ha) ha⟩
  | cons v todo ih =>
    obtain ⟨_,ready,next⟩ := plan
    obtain ⟨B,hb⟩ := ih next
    have hf := Ranked.lam (Γ := past.map A) hb (h v).1
    simp only [assemble]
    cases hv : p v with
    | none => exact ⟨_,hf⟩
    | some t =>
      exact ⟨_,.ap hf (((h v).2 t hv).rename _ (fun i _ hi => (lookup A ready i).trans hi))⟩

/-- Discard any outer quantifiers. Return to the original kind context. -/
private theorem looseLambda {Γ : OCtx K} {C : Con K .star} {t : Tm}
    (h : Ranked r Γ (.lam t) C) : ∃ A B, A.Fits r ∧ Ranked r (A :: Γ) t B := by
  have hb := h.body
  clear h
  induction hb with
  | arr _ ha ht => exact ⟨_,_,ha,ht⟩
  | @all W Δ T k U _ hk _ ih =>
    obtain ⟨A,B,ha,ht⟩ := ih
    have hs := KSub.Fits.first (Con.dummy_fits W hk)
    have h' := ht.sub _ hs
    rw [List.map_cons, OCtx.open_wk] at h'
    exact ⟨_,_,ha.sub hs,h'⟩

private theorem peel {v : V} {A : V → Con K .star} {C : Con K .star}
    (ready : ∀ u ∈ d v, u ∈ past)
    (h : Ranked r (past.map A) (assemble d p past (v :: todo)) C) :
    ∃ U B, U.Fits r ∧ (∀ t, p v = some t → Ranked r ((d v).map A) t U) ∧
      Ranked r (U :: past.map A) (assemble d p (v :: past) todo) B := by
  simp only [assemble] at h
  cases e : p v with
  | none =>
    rw [e] at h
    obtain ⟨U,B,hu,hb⟩ := looseLambda h
    exact ⟨U,B,hu,by simp,hb⟩
  | some t =>
    rw [e] at h
    obtain ⟨U,B,hf,hx⟩ := h.inv_ap
    refine ⟨U,B,hx.fits,?_,hf.inv_lam⟩
    intro t' he
    cases he
    exact Ranked.unrename (slots (d v) past) hx (fun i _ hi => (lookup A ready i).symm.trans hi)

/-- Each decoded type is fixed before decoding any later client.
No old slot changes type when the rest of the solution is filled in. -/
theorem recover {A : V → Con K .star} {C : Con K .star} (plan : Plan d past todo)
    (h : Ranked r (past.map A) (assemble d p past todo) C) :
    ∃ T : V → Con K .star, (∀ u ∈ past, T u = A u) ∧ ∀ v ∈ todo, Node r d p T v := by
  induction todo generalizing past A C with
  | nil => exact ⟨A,by simp⟩
  | cons v todo ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    obtain ⟨U,B,hu,ht,hb⟩ := peel ready h
    let A' := fun u => if u = v then U else A u
    have prior (u) (e : u ∈ past) : A' u = A u := by
      have ne : u ≠ v := fun he => fresh (he ▸ e)
      simp [A',ne]
    have here : A' v = U := ite_eq_left rfl
    have ctx : (v :: past).map A' = U :: past.map A := by
      rw [List.map_cons, here, List.map_congr_left prior]
    rw [← ctx] at hb
    obtain ⟨T,agree,rest⟩ := ih next hb
    have old (u) (e : u ∈ past) : T u = A u :=
      (agree u (List.mem_cons_of_mem _ e)).trans (prior u e)
    have now : T v = U := (agree _ (by simp)).trans here
    refine ⟨T,old,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | he
    · unfold Node
      rw [now, List.map_congr_left (fun u e => old u (ready u e))]
      exact ⟨hu,ht⟩
    · exact rest w he

theorem decode {B : Con K .star} (plan : Plan d [] todo) (all : ∀ v, v ∈ todo)
    (h : Ranked r [] (assemble d p [] todo) B) :
    ∃ T : V → Con K .star, ∀ v, Node r d p T v := by
  obtain ⟨T,_,done⟩ := recover (A := fun _ => Con.dummy K .star) plan h
  exact ⟨T,fun v => done _ (all v)⟩

theorem exactOrder (plan : Plan d [] todo) (all : ∀ v, v ∈ todo) :
    AtOrder r d p ↔ TypAt r 0 (assemble d p [] todo) := by
  constructor
  · rintro ⟨K,A,h⟩
    obtain ⟨B,hb⟩ := compileRanked h plan
    exact ⟨K,[],B,rfl,by simp,hb⟩
  · rintro ⟨K,Γ,B,he,_,hb⟩
    have e := List.length_eq_zero_iff.mp he
    subst Γ
    exact ⟨K,decode plan all hb⟩

end Compiler

/-- The same single ground symbol suffices for all ports simultaneously. -/
theorem lower (fin : FiniteGraph V) (acyc : Acyclic d) (h : Unbounded d p) :
    ∃ A : V → Con [.star] .star, ∀ v, Node 1 d p A v := by
  classical
  obtain ⟨todo,plan,all⟩ := schedule fin acyc
  obtain ⟨K,A,hA⟩ := h
  obtain ⟨_,ht⟩ := compileOmega hA plan
  obtain ⟨_,hh⟩ := closed_collapse ht
  exact decode plan all (hh.toRanked Target.singletonNames)

end TLCA12.Network
