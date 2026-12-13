import TLCA12.NetworkCycle

/-!
Universal descent to order one is equivalent to acyclicity.
The separation input and the collapse input are Xuyang Peng's theorems.
-/
namespace TLCA12.Network
open FomegaCollapse

variable {V : Type} {K : List Kind} {r : Nat} {d : V → List V} {p : V → Option Tm}

/-- A solution at unrestricted order has a single finite bound on a finite graph. -/
theorem finiteOrder (fin : FiniteGraph V) : Unbounded d p ↔ ∃ i, AtOrder i d p := by
  constructor
  · rintro ⟨K,A,h⟩
    have one (v) : ∃ i, Node i d p A v := by
      cases hv : p v with
      | none =>
        obtain ⟨i,hi⟩ := (A v).finite_order
        exact ⟨i,hi,by simp [hv]⟩
      | some t =>
        obtain ⟨i,ht⟩ := (h v t hv).finite_order
        exact ⟨i,ht.fits,by simpa [hv] using ht⟩
    have many (xs : List V) : ∃ i, ∀ v ∈ xs, Node i d p A v := by
      induction xs with
      | nil => exact ⟨0, by simp⟩
      | cons v xs ih =>
        obtain ⟨i,hi⟩ := one v
        obtain ⟨j,hj⟩ := ih
        refine ⟨max i j,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hx
        · exact ⟨hi.1.mono (Nat.le_max_left ..),
            fun t e => (hi.2 t e).mono (Nat.le_max_left ..)⟩
        · exact ⟨(hj u hx).1.mono (Nat.le_max_right ..),
            fun t e => ((hj u hx).2 t e).mono (Nat.le_max_right ..)⟩
    obtain ⟨xs,_,cover⟩ := fin
    obtain ⟨i,hi⟩ := many xs
    exact ⟨i,K,A,fun v => hi v (cover v)⟩
  · rintro ⟨i,h⟩
    exact h.omega

private theorem normalRen {t : Tm} (h : t.Normal) (ρ : Nat → Nat) :
    (t.ren ρ).Normal := by
  induction t generalizing ρ with
  | var => trivial
  | lam t ih => exact ih h (Tm.up ρ)
  | ap f x ih jh =>
    obtain ⟨hf,hx,e⟩ := h
    refine ⟨ih hf _,jh hx _,?_⟩
    cases f with
    | lam t => exact False.elim (e t rfl)
    | var | ap => simp [Tm.ren]

theorem Circuit.normal (c : Circuit d) [DecidableEq V] [DecidablePred c.live]
    {b : Tm} (h : b.Normal) (v : V) : (c.label b v).Normal := by
  unfold Circuit.label
  split
  · apply normalRen
    split
    · exact h
    · trivial
  · trivial

/-- All vertices have definitions and every body is beta-normal.
The *same* labelling realizes the specified cutoff across all finite orders. -/
theorem hierarchy (cyc : ¬ Acyclic d) (r : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, AtOrder i d (fun v => some (t v)) ↔ r < i := by
  classical
  obtain ⟨c⟩ := circuit cyc
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness r = .lam b := ⟨_,rfl⟩
  have hn := Tm.witness_normal r
  rw [hb] at hn
  refine ⟨c.label b,c.normal hn,fun i => ?_⟩
  rw [c.exactEnd, ← hb, witness_exact_order]

def Descends (d : V → List V) (i : Nat) :=
  ∀ p, Unbounded d p → AtOrder i d p

/-- A single finite bound ≥ 1 works for every labelling exactly on DAGs. -/
theorem classification (fin : FiniteGraph V) (hr : 1 ≤ r) :
    Descends d r ↔ Acyclic d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro cyc
    obtain ⟨t,_,cut⟩ := hierarchy cyc r
    have high := (cut (r+1)).mpr (Nat.lt_succ_self _)
    exact Nat.lt_irrefl r ((cut r).mp (h _ high.omega))
  · intro acyc p h
    exact AtOrder.mono ⟨[.star],lower fin acyc h⟩ hr

/-- Even asking only about total, normal definitions detects every cycle. -/
theorem normalCriterion (fin : FiniteGraph V) :
    (∀ t : V → Tm, (∀ v, (t v).Normal) → Unbounded d (fun v => some (t v)) →
      AtOrder 1 d (fun v => some (t v))) ↔ Acyclic d := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro cyc
    obtain ⟨t,normal,cut⟩ := hierarchy cyc 1
    exact Nat.lt_irrefl 1 ((cut 1).mp (h t normal ((cut 2).mpr (by decide)).omega))
  · intro acyc t _ h
    exact (classification fin (Nat.le_refl 1)).mpr acyc _ h

/-- Close an open definition by abstracting in local slot order, nearest first. -/
def close (t : Tm) (n : Nat) := Nat.repeat Tm.lam n t

def arrows (Γ : OCtx K) (B : Con K .star) := Γ.foldl (fun T A => Con.arr A T) B

theorem asArrows {Γ : OCtx K} {t : Tm} {B : Con K .star}
    (fit : ∀ A ∈ Γ, A.Fits r) :
    Ranked r Γ t B ↔ Ranked r [] (close t Γ.length) (arrows Γ B) := by
  induction Γ generalizing t B with
  | nil => exact Iff.rfl
  | cons A Γ ih =>
    have rest : ∀ U ∈ Γ, U.Fits r := fun U hu => fit U (List.mem_cons_of_mem _ hu)
    have next := ih (t := .lam t) (B := .arr A B) rest
    have he : close t (A :: Γ).length = close (.lam t) Γ.length := by
      suffices g : ∀ n, close t (n+1) = close (.lam t) n from g _
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Tm.lam ih
    rw [he]
    change _ ↔ Ranked r [] _ (arrows Γ (.arr A B))
    rw [← next]
    exact ⟨fun h => .lam h (fit A (by simp)), fun h => h.inv_lam⟩

end TLCA12.Network
