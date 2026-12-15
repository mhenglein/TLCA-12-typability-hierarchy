import TLCA12.ParameterPriceTree

/-! A phase may use a home entry at most once. Count first with
all cheap occurrences, then with only the original context. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {n : Nat} {f : Nat → Ty K} {A : Ty K}

theorem distinct (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (b : A.Conv (iterate t (2^n) ((lhs n).read f))) (w : Forest s t D A) :
    2^n ≤ D.length := by
  have u := unwrap (n := n) (f := f) (d := 1) h v
  rw [Nat.one_mul] at u
  have choose (i : Fin (2^n)) :
      ∃ a ∈ D, Represent (trace s t (f 0)) (2^n) i.val (trace s t a) := by
    have r := subtrees (n := n) (f := f) (d := 1) h v 0 (2^n)
      (by rw [Nat.one_mul]; omega) i.val i.isLt
    rw [Nat.one_mul,Nat.zero_add] at r
    unfold Forest at w
    rw [nf_eq b] at w
    have g : Known s t D (diagonal s t (f 0) (2^n) i) := w r
    obtain ⟨a,m,c,d,e⟩ := g
    obtain ⟨l,z,p⟩ := reflects h (f 0) i
    refine ⟨a,m,c+l,max d z,?_⟩
    intro x y hx hy
    rw [p _ _ (by omega) (by omega),e _ _ (by omega) (by omega),Nat.add_assoc]
  obtain ⟨g,p⟩ := Classical.axiomOfChoice choose
  have sub : ((List.finRange (2^n)).map g) ⊆ D := by
    intro a e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact (p i).1
  have neq (i j : Fin (2^n)) (l : i.val < j.val) (e : g i = g j) : False := by
    have a := (p i).2
    rw [e] at a
    exact Represent.same (u.gain h) l a (p j).2
  have nd : ((List.finRange (2^n)).map g).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro i j ne eq
    rcases Nat.lt_or_gt_of_ne (fun e => ne (Fin.ext e)) with z|z
    · exact neq i j z eq
    · exact neq j i z eq.symm
  simpa only [List.length_map,List.length_finRange] using nd.length_le_of_subset sub

theorem tariff (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (b : A.Conv (iterate t (2^n) ((lhs n).read f))) (ok : A.Fits 2) :
    4 * 2^n ≤ size A + 1 + 2*K.length := by
  obtain ⟨C,E,sub,bill,w⟩ := priced_forest h ok
  have a := distinct h v b (w (C++E)
    (fun _ e => List.mem_append_left _ e) (fun _ e => List.mem_append_right _ e))
  have y := distinct h v b (w (home K++E)
    (fun _ e => List.mem_append_left _ (sub e)) (fun _ e => List.mem_append_right _ e))
  rw [List.length_append] at a y
  rw [home_length] at y
  omega

theorem fixed_tariff (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : A.Conv ((lhs n).read f)) (ok : A.Fits 2) :
    4 * 2^n ≤ size A + 1 + 2*K.length := by
  apply tariff (f := f) (s := s) (t := KSub.identity) _ _ _ ok
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Pairs.Holds,Con.sub_id];exact v
  · have e (a : Ty K) (d : Nat) : iterate KSub.identity d a = a := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ,Con.sub_id,ih]
    rw [e];exact b

theorem moved_tariff (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : A.Conv ((rhs n).read f)) (ok : A.Fits 2) :
    4 * 2^n ≤ size A + 1 + 2*K.length := by
  apply fixed_tariff (n := n) (f := fun x => (f x).sub s) (s := s) _ _ ok
  · rw [read_sub,read_sub]
    exact v.sub s
  · rw [read_sub]
    exact b.trans v.symm

end TLCA12.Offset.Pattern.Parameter.Charge
