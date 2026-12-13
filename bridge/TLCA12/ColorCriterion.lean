import TLCA12.ColorFlow
import TLCA12.ColorSequent

/-!
The dichotomy even at a fixed kind context. A cycle missing all marks can be
realized in that very context. All its other interfaces can stay literal.
-/
namespace TLCA12.Color
open FomegaCollapse Network Interface

variable {V : Type} {K : List Kind} {d : V → List V} {S : V → Option (Simple K)}
  {p : V → Option Tm} {r : Nat} {R : V → Option (KVar K .star)}

def fixes {X : Type} (marks : V → Option X) (f : X → Con K .star) (A : V → Con K .star) :=
  ∀ v s, marks v = some s → A v = f s

theorem Simple.fits (s : Simple K) (r : Nat) : s.source.Fits r := by
  induction s with
  | atom => exact Nat.zero_le _
  | arr _ _ ha hb => exact ⟨ha,hb⟩

private theorem bypass (cyc : ¬ Acyclic (partialGraph d S)) :
    ∃ c : Circuit d, ∀ v, c.live v → S v = none := by
  let shadow := fun v => (S v).map (fun _ => Shape.leaf)
  have same : residual d shadow = partialGraph d S := by
    funext v
    unfold residual partialGraph
    congr 1
    funext u
    cases e : S u <;> simp [shadow,e]
  obtain ⟨c,h⟩ := route (d := d) (S := shadow) (same.symm ▸ cyc)
  exact ⟨c,fun v hv => by simpa [shadow] using h v hv⟩

/-- Source marks are exact, even for internal arrows. The lower bound
allows the target to change kind context and drop *all* the marks. -/
theorem strict (cyc : ¬ Acyclic (partialGraph d S)) (r : Nat) :
    ∃ p, Normal p ∧
      (∃ A : V → Con K .star, fixes S Simple.source A ∧ ∀ v, Node (r+1) d p A v) ∧
      ∀ i, AtOrder i d p → r < i := by
  classical
  obtain ⟨c,free⟩ := bypass cyc
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness r = .lam b := ⟨_,rfl⟩
  obtain ⟨a,high⟩ := Positive.witness_exists r
  have normal := Tm.witness_normal r
  rw [hb] at high normal
  let ρ : KRen [] K := fun ⦃_⦄ x => nomatch x
  let P := a.ren ρ
  have top : Ranked (r+1) [] (.lam b) (.arr P P) := high.ren ρ
  let A (v : V) := ((S v).map Simple.source).getD P
  have outside (v s) (e : S v = some s) : A v = s.source := by simp [A,e]
  have inside (v) (e : c.live v) : A v = P := by simp [A,free v e]
  refine ⟨partialLabel c b,?_,⟨A,outside,?_⟩,?_⟩
  · intro v t e
    unfold partialLabel at e
    split at e
    · cases e
      exact c.normal (b := b) normal v
    · contradiction
  · intro v
    constructor
    · cases e : S v with
      | none => simpa only [A,e,Option.map_none,Option.getD_none] using top.fits.1
      | some s => rw [outside _ _ e]; exact s.fits _
    intro t e
    by_cases h : c.live v
    · rw [partialLabel,ite_eq_left h] at e
      cases e
      rw [Circuit.label,ite_eq_left h,inside _ h]
      have small : Ranked (r+1) ([c.parent v].map A)
          (if v = c.root then b else .var 0) P := by
        rw [List.map_cons,inside _ (c.link v h).2]
        split
        · exact top.inv_lam
        · exact .var rfl top.fits.1
      have ready : ∀ u ∈ [c.parent v], u ∈ d v := by simpa using (c.link v h).1
      exact small.rename _ (fun i _ hi => (Network.lookup A ready i).trans hi)
    · simp [partialLabel,h] at e
  · intro i f
    have low := Interface.recover c f
    rw [← hb] at low
    exact (witness_exact_order r i).mp low

theorem criterion (fin : FiniteGraph V) (hr : 1 ≤ r) :
    (∀ p A, Solves d p A → fixes S Simple.source A →
      ∃ b, ∀ k ≥ b, ∃ B, fixes S (Simple.target k) B ∧ ∀ v, Node r d p B v) ↔
      Acyclic (partialGraph d S) := by
  constructor
  · intro lower
    apply Classical.byContradiction
    intro cyc
    obtain ⟨p,_,⟨A,pa,ha⟩,hard⟩ := strict cyc r
    obtain ⟨b,h⟩ := lower p A (fun v t e => ((ha v).2 t e).omega) pa
    obtain ⟨B,_,hb⟩ := h b (Nat.le_refl _)
    exact Nat.lt_irrefl r (hard r ⟨K,B,hb⟩)
  · intro dag p A sol marks
    have conv : accepts S A := fun v s e => by rw [marks v s e]; exact .refl _
    obtain ⟨b,hb⟩ := preserve fin sol conv dag
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨B,h,eq⟩ := hb k hk
    exact ⟨B,eq,fun v => ⟨(h v).1.mono hr,fun t e => ((h v).2 t e).mono hr⟩⟩

def atoms (R : V → Option (KVar K .star)) (v : V) := (R v).map Simple.atom

/-- An exact criterion with identical literal annotations on both sides. -/
theorem literal (fin : FiniteGraph V) (hr : 1 ≤ r) :
    (∀ p A, Solves d p A → fixes R Con.var A →
      ∃ B, fixes R Con.var B ∧ ∀ v, Node r d p B v) ↔
      Acyclic (partialGraph d (atoms R)) := by
  have lit (A : V → Con K .star) : fixes R Con.var A ↔ fixes (atoms R) Simple.source A := by
    constructor
    · intro h v s e
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
      exact h v x hx
    · exact fun h v x e => h v (.atom x) (by simp [atoms,e])
  have out (B : V → Con K .star) (k : Nat) :
      fixes R Con.var B ↔ fixes (atoms R) (Simple.target k) B := by
    constructor
    · intro h v s e
      obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp e
      exact h v x hx
    · exact fun h v x e => h v (.atom x) (by simp [atoms,e])
  rw [← criterion fin hr]
  constructor
  · intro h p A sol eq
    obtain ⟨B,f,hb⟩ := h p A sol ((lit A).mpr eq)
    exact ⟨0,fun k _ => ⟨B,(out B k).mp f,hb⟩⟩
  · intro h p A sol eq
    obtain ⟨b,hb⟩ := h p A sol ((lit A).mp eq)
    obtain ⟨B,f,hB⟩ := hb b (Nat.le_refl _)
    exact ⟨B,(out B b).mpr f,hB⟩

end TLCA12.Color
