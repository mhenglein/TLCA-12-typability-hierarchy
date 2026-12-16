import TLCA12.ParameterCompose

/-! A binder pays the possible two-unit allowance for its body. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {v : KSub V K} {q : Args K j i}

theorem Fees.push {a : Con (k :: V) i} {b : Con K k} (l : k.order ≤ 1)
    (g : Fees s t a (addArg v b) q) :
    Fees s t (.lam a) v (.push b q) := by
  obtain ⟨C,E,c,r,w⟩ := g
  refine ⟨C,E,c,?_,?_⟩
  · rw [size]
    have := extra_le a
    have := kind_pos k
    omega
  intro D u g' f h p m
  cases m with
  | @push _ _ x _ p _ e z a' =>
    have y := w u g' (h.extend l e z) a'
    apply y.conv
    apply Args.conv
    rw [Con.sub,← plug a f x]
    exact (Con.Conv.beta _ _).symm

theorem Fees.lam {a : Con (.star :: V) i}
    (g : Fees s t a (addArg v (blank K .star)) (.nil : Args K i i)) :
    Fees s t (.lam a) v (.nil : Args K (.arr .star i) (.arr .star i)) := by
  obtain ⟨C,E,c,r,w⟩ := g
  refine ⟨C,E,c,?_,?_⟩
  · rw [size,Cost.kinds]
    have := extra_le a
    omega
  intro D u g' f h p m
  cases m
  intro x z
  have b : Forest s t D x := z
  have y := w u g' (h.extend (Nat.zero_le _) (b.root.link _) z) .nil
  apply y.conv
  rw [Args.run,Args.run,Con.sub,← plug a f x]
  exact (Con.Conv.beta _ _).symm

theorem fees (h : Commute s t) (a : Con V i) (ok : a.Fits 2)
    (v : KSub V K) (q : Args K j i) (l : j.order ≤ 1) : Fees s t a v q := by
  induction a generalizing j with
  | var x => exact Fees.var h x l
  | all i a =>
    cases q
    exact Fees.all h a
  | arr a b p z =>
    cases q
    exact .arr (p ok.1 v .nil l) (z ok.2 v .nil l)
  | @ap V i k f a ih ia =>
    have d : i.order ≤ 1 := Nat.le_of_succ_le_succ (Nat.max_le.mp ok.1.order).1
    exact .ap h l d (ih ok.1 v _ l) (ia ok.2 v .nil d)
  | @lam V i k a p =>
    cases q with
    | nil =>
      have d : i.order = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.max_le.mp l).1)
      obtain rfl := Arity.ground d
      exact .lam (p ok.2 _ .nil (Nat.max_le.mp l).2)
    | push b q =>
      have d : i.order ≤ 1 := Nat.le_of_succ_le_succ (Nat.max_le.mp ok.1).1
      exact .push d (p ok.2 _ q l)

theorem priced_forest (h : Commute s t) {A : Ty K} (ok : A.Fits 2) :
    ∃ C E : List (Ty K), C ⊆ home K ∧ 2*C.length + 4*E.length ≤ size A + 1 ∧
      ∀ D, C ⊆ D → E ⊆ D → Forest s t D A := by
  obtain ⟨C,E,b,u,g⟩ := fees h A ok KSub.identity (.nil : Args K .star .star) (Nat.zero_le _)
  rw [extra_low A (Nat.zero_le _),Nat.add_zero] at u
  refine ⟨C,E,b,u,?_⟩
  intro D c e
  have y := g c e (identity s t D) .nil
  rw [Args.run,Con.sub_id] at y
  exact y

end TLCA12.Offset.Pattern.Parameter.Charge
