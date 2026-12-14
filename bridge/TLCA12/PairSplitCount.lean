import TLCA12.PairSplitLevels

/-! Strict loss somewhere at every step. A list of codes at each vertex
may identify schemes when they supply one another. Count each vertex separately. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

theorem every (g : Common G p r s t A B) (c : Commute s t)
    (no : ¬ AtOrder r G.d p) (n : Nat) :
    ∃ v u, u ∈ G.d v ∧ Drop r t (A u) n := by
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨[],_,PairSplit.ordinary g c (k := fun _ => n) ?_⟩
  intro v e he
  exact Classical.byContradiction fun d =>
    fail ⟨v,_,List.mem_map.mpr ⟨e,he,rfl⟩,d⟩

variable {C : Type} {N : Nat}

def Codes (r : Nat) (t : KSub K K) (A : V → Con K .star)
    (N : Nat) (f : V → Nat → C) :=
  ∀ v i j, i < j → j ≤ N → f v i = f v j → Supplies r (decl t (A v) j) (decl t (A v) i)

theorem count (g : Common G p r s t A B) (c : Commute s t)
    (no : ¬ AtOrder r G.d p) {vs : List V} (unique : vs.Nodup) (cover : ∀ v, v ∈ vs)
    {f : V → Nat → C} (ok : Codes r t A N f)
    {cs : V → List C} (mem : ∀ v i, i ≤ N → f v i ∈ cs v) :
    N + vs.length ≤ (vs.map fun v => (cs v).length).sum := by
  have pick (n : Fin N) : ∃ u, Drop r t (A u) n.val := by
    obtain ⟨_,u,_,h⟩ := every g c no n.val
    exact ⟨u,h⟩
  obtain ⟨u,h⟩ := Classical.axiomOfChoice pick
  let a (i : Fin N) := (u i,f (u i) i.val)
  let b (v : V) := (v,f v N)
  have diff (i j : Fin N) (lt : i.val < j.val) (eq : a i = a j) : False := by
    obtain ⟨uv,same⟩ := Prod.mk.inj eq
    rw [← uv] at same
    exact gap g.bounded g.second (g.out _) (h i) (Nat.le_refl _) lt
      (ok _ _ _ lt (Nat.le_of_lt j.isLt) same)
  let xs := (List.finRange N).map a ++ vs.map b
  have nd : xs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · apply List.Pairwise.imp _ (List.nodup_finRange N)
      intro i j ne eq
      rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with l|l
      · exact diff i j l eq
      · exact diff j i l eq.symm
    · exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).1) unique
    · intro x hx y hy eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      obtain ⟨rfl,same⟩ := Prod.mk.inj eq
      exact gap g.bounded g.second (g.out _) (h i) (Nat.le_refl _) i.isLt
        (ok _ _ _ i.isLt (Nat.le_refl _) same)
  have sub : xs ⊆ vs.flatMap (fun v => (cs v).map (Prod.mk v)) := by
    intro x hx
    apply List.mem_flatMap.mpr
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨u i,cover _,List.mem_map.mpr ⟨_,mem _ _ (Nat.le_of_lt i.isLt),rfl⟩⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact ⟨v,cover _,List.mem_map.mpr ⟨_,mem _ _ (Nat.le_refl _),rfl⟩⟩
  simpa only [xs,List.length_append,List.length_map,List.length_finRange,
    List.length_flatMap] using nd.length_le_of_subset sub

end TLCA12.Offset.PairSplit
