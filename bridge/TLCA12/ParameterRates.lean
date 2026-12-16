import TLCA12.ParameterFees

/-! A bare high variable borrows two units. At an application headed
by that variable the operand itself pays them. No reference for the
operand is needed, even if it is a complicated first-order function. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {v : KSub V K} {q : Args K j i}

theorem Fees.low (h : Commute s t) (x : KVar V i) (l : i.order ≤ 1) :
    Fees s t (.var x) v q := by
  by_cases b : sample (v x) ∈ home K
  · refine ⟨[sample (v x)],[],?_,?_,?_⟩
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact b
    · rw [extra_low _ l]; exact Nat.le_refl _
    · intro D c _ u a p m
      apply m.ready
      obtain ⟨r,z|w⟩ := a x
      · exact read_neutral h l z.1 r (c List.mem_cons_self)
      · exact w.1
  · refine ⟨[],[],List.nil_subset _,Nat.zero_le _,?_⟩
    intro D _ _ u a p m
    exact m.ready (((a x).2.resolve_left (fun z => b (z.2 l))).1)

theorem Fees.var (h : Commute s t) (x : KVar V i) (l : j.order ≤ 1) :
    Fees s t (.var x) v q := by
  by_cases b : i.order ≤ 1
  · exact .low h x b
  refine ⟨[],[sample (q.run (v x))],List.nil_subset _,?_,?_⟩
  · rw [extra,ite_eq_right b];exact Nat.le_refl _
  intro D _ e u a p m
  exact read_neutral h l (p.zero (a.high x b)) (m.link (a x).1) (e List.mem_cons_self)

theorem Fees.high (h : Commute s t) (x : KVar V (.arr k i)) (b : Con V k)
    (hi : ¬ (Kind.arr k i).order ≤ 1) (l : j.order ≤ 1) :
    Fees s t ((Con.var x).ap b) v q := by
  refine ⟨[],[sample (q.run (((Con.var x).ap b).sub v))],List.nil_subset _,?_,?_⟩
  · have := leaves_pos b
    have := leaves_cost b
    rw [List.length_nil,List.length_singleton,size,size]
    omega
  intro D _ e u a p m
  apply read_neutral h l _ (m.link (a.inputs.link _)) (e List.mem_cons_self)
  exact p.zero (congrFun (a.high x hi) _)

theorem Fees.all (h : Commute s t) (a : Ty (i :: V)) :
    Fees s t (.all i a) v (.nil : Args K .star .star) := by
  refine ⟨[],[(Con.all i a).sub v],List.nil_subset _,?_,?_⟩
  · have := leaves_pos a
    have := leaves_cost a
    have := kind_pos i
    rw [List.length_nil,List.length_singleton,size]
    omega
  intro D _ e u w p m
  cases m
  exact known_all ((w.inputs.link (.all i a)).known h (e List.mem_cons_self))

end TLCA12.Offset.Pattern.Parameter.Charge
