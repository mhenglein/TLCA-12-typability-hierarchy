import TLCA12.ParameterSubtrees

/-! A lower bound even with maximal sharing of identical subtrees.
For the assumption itself the theorem takes the right action to be
identity. For general actions first take 2^n further right steps. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {n d r : Nat} {f : Nat → Ty K} {A : Ty K}

def diagonal (s t : KSub K K) (A : Ty K) (d : Nat) (i : Fin d) :=
  nf (walk s t A i.val (d-i.val))

theorem reflects (h : Commute s t) (A : Ty K) (i : Fin d) :
    Represent (trace s t A) d i.val (trace s t (diagonal s t A d i)) := by
  refine ⟨0,0,?_⟩
  intro p q _ _
  unfold trace diagonal
  rw [← value_conv (walk_walk h A i.val (d-i.val) p q)]
  exact value_conv (Graph.Observe.conv t q (Graph.Observe.conv s p (conv_nf _)))

theorem no_merge (h : Commute s t) (u : Jump (trace s t A) d 0 1)
    (i j : Fin d) (l : i.val < j.val) :
    diagonal s t A d i ≠ diagonal s t A d j := by
  intro e
  have w := reflects h A j
  rw [← e] at w
  exact Represent.same u l (reflects h A i) w

/-- A dictionary may contain extras and duplicates. It suffices for
the lower bound that every subtree at the one indicated depth is listed. -/
def Covers (B : Ty K) (n : Nat) (xs : List (Ty K)) :=
  ∀ U, Below U n B → U ∈ xs

theorem diagonal_bound (h : Commute s t) (u : Pairs.Holds f s t (lhs n) (rhs n))
    (xs : List (Ty K)) (v : Covers (nf (iterate t (2^n) ((lhs n).read f))) n xs) :
    2^n ≤ xs.length := by
  have a := unwrap (n := n) (f := f) (d := 1) h u
  rw [Nat.one_mul] at a
  let F := diagonal s t (f 0) (2^n)
  have nd : ((List.finRange (2^n)).map F).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j ne eq
    rcases Nat.lt_or_gt_of_ne (fun z => ne (Fin.ext z)) with z|z
    · exact no_merge h (a.gain h) i j z eq
    · exact no_merge h (a.gain h) j i z eq.symm
  have sub : (List.finRange (2^n)).map F ⊆ xs := by
    intro U m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    apply v
    have w := subtrees (n := n) (f := f) (d := 1) h u 0 (2^n)
      (by rw [Nat.one_mul]; omega) i.val i.isLt
    rw [Nat.one_mul,Nat.zero_add] at w
    exact w
  simpa only [List.length_map,List.length_finRange] using nd.length_le_of_subset sub

theorem input_bound (h : Commute s t) (hn : 0 < n)
    (u : Ranked r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t))
    (xs : List (Ty K))
    (v : Covers (nf (iterate t (2^n) (((lhs n).read f).sub s))) n xs) :
    2^n ≤ xs.length := by
  rw [← read_sub] at v
  apply diagonal_bound h _ xs v
  rw [Pairs.Holds,read_sub,read_sub]
  exact ((Con.Conv.sub (from_use hn u) s).trans (h _).symm)

theorem normal_input (hn : 0 < n)
    (u : Ranked r [((lhs n).read f).sub s] (.var 0) ((rhs n).read f))
    (xs : List (Ty K)) (v : Covers (nf (((lhs n).read f).sub s)) n xs) :
    2^n ≤ xs.length := by
  have e (x : Ty K) (m : Nat) : iterate KSub.identity m x = x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ,Con.sub_id,ih]
  apply input_bound (r := r) (f := f) (s := s) (t := KSub.identity) _ hn _ xs
  · rw [e]; exact v
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Con.sub_id]; exact u

end TLCA12.Offset.Pattern.Parameter
