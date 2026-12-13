import TLCA12.ColorCriterion

/-! Marked outputs reflect exact equality even when variable uses are
allowed arbitrary conversion, introduction and elimination. -/
namespace TLCA12.Color
open FomegaCollapse Interface Network

variable {K : List Kind} {r k : Nat} {a b : Con K .star} {s t : Simple K}

private theorem block_nf (k : Nat) (h : Spine.nf a = a) :
    Spine.nf (block k a) = block k a := by
  induction k with
  | zero => exact h
  | succ k ih => rw [block,Spine.nf_all,Spine.nf_ren,ih]

private theorem unpad (h : block k a = block k b) : a = b := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [block,block] at h
    have same : (block k a).ren (KRen.wk (j := Target.arity 2)) =
        (block k b).ren KRen.wk := by injection h
    apply ih
    simpa only [Con.open_wk] using congrArg
      (fun T => T.openAt (Con.dummy K (Target.arity 2))) same

theorem Simple.nf (s : Simple K) (k : Nat) : Spine.nf (s.target k) = s.target k := by
  induction s with
  | atom => exact Spine.nf_of_safe trivial
  | arr _ _ ih jh => rw [target,Spine.nf_arr,block_nf k ih,block_nf k jh]

theorem reflect (h : s.target k = t.target k) : s = t := by
  induction s generalizing t with
  | atom x =>
    cases t with
    | atom y => rw [Simple.target,Simple.target] at h; cases h; rfl
    | arr => contradiction
  | arr a b ih jh =>
    cases t with
    | atom => contradiction
    | arr p q =>
      rw [Simple.target,Simple.target] at h
      obtain ⟨l,r⟩ := Con.arr.inj h
      rw [ih (unpad l),jh (unpad r)]

theorem noCoercion {i : Nat} {Γ : OCtx K} (e : Γ[i]? = some (s.target k))
    (h : Ranked r Γ (.var i) (t.target k)) : s = t := by
  have core : Ranked.Core (s.target k) := by cases s <;> trivial
  have p := h.var_core e core (by rw [s.nf]; exact .base _)
  rw [t.nf] at p
  have finish {y : Con K .star} (z : Ranked.Core y)
      (w : Ranked.VacPrefix (s.target k) y) : s.target k = y := by
    cases w with
    | base => rfl
    | add => contradiction
  exact reflect (finish (by cases t <;> trivial) p)

theorem relay (hr : 1 ≤ r) (k : Nat) (s t : Simple K) :
    Ranked r [s.target k] (.var 0) (t.target k) ↔ s = t := by
  refine ⟨fun h => noCoercion (s := s) rfl h,?_⟩
  rintro rfl
  apply Ranked.var rfl
  rw [← decode_tree]
  exact (Target.read_fits ..).mono hr

/-- Any finite collection of implementations at a common labelled
simple interface obtains one literal result and one context, for all
sufficiently large amounts of padding. -/
theorem implementations (Γ : List (Simple K)) (s : Simple K) (terms : List Tm)
    (h : ∀ m ∈ terms, Omega (Γ.map Simple.source) m s.source) :
    ∃ b, ∀ k ≥ b, ∀ m ∈ terms, Ranked 1 (Γ.map (Simple.target k)) m (s.target k) := by
  induction terms with
  | nil => exact ⟨0,by simp⟩
  | cons m ms ih =>
    obtain ⟨a,ha⟩ := padded (h m List.mem_cons_self)
    obtain ⟨b,hb⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨max a b,fun k hk u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | t
    · exact ha k (Nat.max_le.mp hk).1
    · exact hb k (Nat.max_le.mp hk).2 _ t

namespace Checks

theorem separate (r k : Nat) :
    ¬ Ranked r [Simple.target (K := [.star,.star]) k (.atom .top)]
      (.var 0) (Simple.target k (.atom (.old .top))) := by
  intro h
  have := noCoercion (s := .atom .top) rfl h
  cases this

theorem repeated (x : KVar K .star) (k : Nat) :
    Ranked 1 [Simple.target k (.atom x),Simple.target k (.atom x)] (.var 1) (.var x) :=
  .var rfl (Nat.zero_le _)

theorem missed (x : KVar K .star) (r : Nat) :
    ∃ p, Interface.Normal p ∧
      (∃ A, A true = Con.var x ∧ ∀ v, Node (r+1) (fun v : Bool => [v]) p A v) ∧
      ¬ AtOrder r (fun v => [v]) p := by
  let S := fun v : Bool => if v then some (Simple.atom x) else none
  have h : ¬ Acyclic (partialGraph (fun v => [v]) S) := by
    intro ac
    exact ac false ⟨0,.snoc .nil (by simp [partialGraph,S])⟩
  obtain ⟨p,hn,⟨A,eq,sol⟩,low⟩ := strict h r
  exact ⟨p,hn,⟨A,eq true _ rfl,sol⟩,fun t => Nat.lt_irrefl _ (low r t)⟩

end Checks
end TLCA12.Color
