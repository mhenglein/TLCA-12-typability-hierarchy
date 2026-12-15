import TLCA12.ParameterBound

/-! Even a convertible representative of order at most two pays
for every phase, regardless of the order of the actions. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {A B : Ty K} {n : Nat} {f : Nat → Ty K}

theorem price (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (b : B.Conv (iterate t (2^n) ((lhs n).read f))) (ok : B.Fits 2) :
    2^n ≤ leaves B := by
  obtain ⟨D,l,w⟩ := forest h ok
  unfold Forest at w
  rw [nf_eq b] at w
  have u := unwrap (n := n) (f := f) (d := 1) h v
  rw [Nat.one_mul] at u
  have pick (i : Fin (2^n)) : ∃ a ∈ D, Represent (trace s t (f 0)) (2^n) i.val (trace s t a) := by
    have r := subtrees (n := n) (f := f) (d := 1) h v 0 (2^n)
      (by rw [Nat.one_mul]; omega) i.val i.isLt
    rw [Nat.one_mul,Nat.zero_add] at r
    have g : Known s t D (diagonal s t (f 0) (2^n) i) := w r
    obtain ⟨a,m,c,d,e⟩ := g
    refine ⟨a,m,c,d,?_⟩
    intro p q hp hq
    unfold trace
    rw [← value_conv (walk_walk h (f 0) i.val (2^n-i.val) p q)]
    exact (value_conv (Graph.Observe.conv t q (Graph.Observe.conv s p (conv_nf _)))).trans
      (e p q hp hq)
  obtain ⟨g,p⟩ := Classical.axiomOfChoice pick
  have sub : (List.finRange (2^n)).map g ⊆ D := by
    intro x e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact (p i).1
  have sep (i j : Fin (2^n)) (a : i.val < j.val) (e : g i = g j) : False := by
    have z := (p j).2
    rw [← e] at z
    exact Represent.same (u.gain h) a (p i).2 z
  have nd : ((List.finRange (2^n)).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j ne eq
    rcases Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with z|z
    · exact sep i j z eq
    · exact sep j i z eq.symm
  simpa only [List.length_map,List.length_finRange] using
    Nat.le_trans (nd.length_le_of_subset sub) l

theorem fixed_price (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : B.Conv ((lhs n).read f)) (ok : B.Fits 2) : 2^n ≤ leaves B := by
  apply price (f := f) (s := s) (t := KSub.identity) _ _ _ ok
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Pairs.Holds,Con.sub_id];exact v
  · have e (a : Ty K) (d : Nat) : iterate KSub.identity d a = a := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ,Con.sub_id,ih]
    rw [e];exact b

theorem moved_price (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : B.Conv ((rhs n).read f)) (ok : B.Fits 2) : 2^n ≤ leaves B := by
  apply fixed_price (n := n) (f := fun x => (f x).sub s) (s := s) _ _ ok
  · rw [read_sub,read_sub]
    exact v.sub s
  · rw [read_sub]
    exact b.trans v.symm

end TLCA12.Offset.Pattern.Parameter.Raw
