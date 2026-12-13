import TLCA12.InterfaceShape

/-!
A solution at unrestricted order descends to the binary calculus if every
cycle meets a declaration with a quantifier-free visible arrow tree.
The conclusion also fixes the new types at all such declarations.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {V : Type} {K : List Kind} {A : V → Con K .star}
  {d : V → List V} {p : V → Option Tm} {T : V → Tree}
  {B : V → Ty Target.OnlyBase}

def BinarySolution (d : V → List V) (p : V → Option Tm) (B : V → Ty Target.OnlyBase) :=
  (∀ v, Target.Binary (B v)) ∧
  ∀ v t, p v = some t → Target.Mini ((d v).map B) t (B v)

theorem BinarySolution.atOne (sol : BinarySolution d p B) : AtOrder 1 d p := by
  refine ⟨[.star],fun v => Target.read Target.singletonNames (B v),
    fun v => ⟨Target.read_fits ..,?_⟩⟩
  intro t ht
  simpa only [List.map_map, Function.comp_def] using
    (sol.2 v t ht).has.toRanked Target.singletonNames

/-- All uses, including repeated slots, share one truncation depth. -/
theorem truncate (fin : FiniteGraph V) (h : ∀ v, Solved d p T v) :
    ∃ k₀, ∀ k ≥ k₀, BinarySolution d p (fun v => Target.eval k (T v) Target.initial) := by
  let holds (v : V) (k : Nat) := ∀ t, p v = some t →
    Target.Mini (Target.display k Target.initial ((d v).map T)) t
      (Target.eval k (T v) Target.initial)
  have one (v : V) : ∃ b, ∀ k ≥ b, holds v k := by
    cases e : p v with
    | none => exact ⟨0,by simp [holds,e]⟩
    | some t =>
      obtain ⟨b,hb⟩ := h v t e
      exact ⟨b,fun k hk => by simpa [holds,e] using hb k hk Target.initial⟩
  have many (xs : List V) : ∃ b, ∀ k ≥ b, ∀ v ∈ xs, holds v k := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons v xs ih =>
      obtain ⟨b,hb⟩ := one v
      obtain ⟨c,hc⟩ := ih
      refine ⟨max b c,?_⟩
      intro k hk u hu
      rcases List.mem_cons.mp hu with rfl | hx
      · exact hb k (Nat.max_le.mp hk).1
      · exact hc k (Nat.max_le.mp hk).2 u hx
  obtain ⟨xs,_,all⟩ := fin
  obtain ⟨b,hb⟩ := many xs
  refine ⟨b,fun k hk => ⟨fun v => Target.binaryEval ..,?_⟩⟩
  intro v t ht
  simpa only [Target.display, List.map_map, Function.comp_def] using hb k hk v (all v) t ht

/-- Keep an edge for scheduling precisely when its supplier exposes a
quantifier. The actual judgments always use every original slot. -/
noncomputable def active (d : V → List V) (A : V → Con K .star) (v : V) :=
  (d v).filter (fun u => exposed (Spine.nf (A u)))

theorem preserve (fin : FiniteGraph V) (src : Solves d p A) (dag : Acyclic (active d A)) :
    ∃ k₀, ∀ k ≥ k₀, ∃ B, BinarySolution d p B ∧
      ∀ v, exposed (Spine.nf (A v)) = false →
        B v = Target.eval k (decorate (Spine.nf (A v))) Target.initial := by
  have cut : ∀ v u, u ∈ d v → u ∈ active d A v ∨ Rigid (forms (model.baseEnv K) A u) := by
    intro v u hu
    cases e : exposed (Spine.nf (A u)) with
    | true => exact .inl (List.mem_filter.mpr ⟨hu,e⟩)
    | false => exact .inr (rigid e)
  obtain ⟨T,obs,hT⟩ := observeNetwork fin src (model.baseOk K) dag cut
  obtain ⟨b,hb⟩ := truncate fin hT
  refine ⟨b,fun k hk => ⟨_,hb k hk,?_⟩⟩
  intro v clearType
  obtain ⟨x,n,e⟩ := obs v
  rw [← e]
  exact congrArg (fun X => Target.eval k X Target.initial) (shape clearType _ _ _)

theorem obstruction (fin : FiniteGraph V) (src : Solves d p A) (high : ¬ AtOrder 1 d p) :
    ∃ v, Before (active d A) v v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨b,hb⟩ := preserve fin src (fun v hv => h ⟨v,hv⟩)
  obtain ⟨_,sol,_⟩ := hb b (Nat.le_refl _)
  exact high sol.atOne

end TLCA12.Interface
