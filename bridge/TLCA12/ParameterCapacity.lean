import TLCA12.ParameterProfile

/-! All proper types over a first-order context are accounted for by
its parameters, independently of arity or the internal kind bounds. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine
variable {K V : List Kind} {i j k : Kind}
open Scheme SpanTest
variable {s t : KSub K K}

theorem testVar (s t : KSub K K) (p q : Nat) {a b : Con K k}
    (u : eval a (zeros K) = zero k) (v : eval b (zeros K) = zero k) :
    (test s t p q).Tracks k a b := by
  induction k with
  | star => exact Or.inl (u.trans v.symm)
  | arr i j _ ih =>
    intro x y _
    exact ih (congrFun u _) (congrFun v _)

theorem testSelf (s t : KSub K K) (p q : Nat) (a : Con K k) :
    (test s t p q).Tracks k a a := by
  have w := Rule.fundamental (R := test s t p q) a
    (s := KSub.identity) (t := KSub.identity) (fun ⦃_⦄ _ => testVar s t p q rfl rfl)
  simpa only [Con.sub_id] using w

theorem capacityHead (h : Commute s t) {a b : Con K k}
    (lo : k.order ≤ 1)
    (g : Good s t (fun ρ => readZero k (eval b ρ)))
    (e : ∀ p q, (test s t p q).Tracks k (walk s t a p q) (walk s t b p q))
    (z : Con K k) : (classified s t).Tracks k a z := by
  induction k with
  | star =>
    by_cases same : ∀ p q, value (walk s t a p q) = value (walk s t b p q)
    · obtain ⟨x,c,n,g⟩ := g
      refine ⟨x,c,n,?_⟩
      intro p q hp hq
      have u := same p q
      rw [value,value,eval_walk,eval_walk] at u
      exact u.trans (g p q hp hq)
    · obtain ⟨p,hp⟩ := Classical.not_forall.mp same
      obtain ⟨q,hq⟩ := Classical.not_forall.mp hp
      rcases e p q with eq|⟨d,c,u,w⟩
      · exact (hq eq).elim
      · exact inheritGood h u w
  | arr i j _ ih =>
    have ord : i = .star := by
      cases i with
      | star => rfl
      | arr => simp only [Kind.order] at lo;omega
    subst i
    intro x y v
    apply ih (b := b.ap (blank K .star)) (Nat.max_le.mp lo).2
    · have eq : (fun ρ => readZero j (eval (b.ap (blank K .star)) ρ)) =
          (fun ρ => readZero (.arr .star j) (eval b ρ)) := by
        funext ρ
        rw [eval,blank_eval]
        rfl
      rw [eq]
      exact g
    · intro p q
      rw [walk_ap,walk_ap]
      exact e p q (Or.inr ⟨x,0,v,fun _ => rfl⟩)

theorem capacity (d : Bounded 1 K) (h : Commute s t) (a : Ty K) :
    Good s t (eval a) := by
  have aux : ∀ ⦃k⦄ (x : KVar K k),
      (classified s t).Tracks k (.var x) (.var x) := by
    intro k x
    exact capacityHead (b := .var x) h (LiftSite.bound d x)
      ⟨some ⟨k,x⟩,0,0,fun _ _ _ _ => rfl⟩ (fun p q => testSelf s t p q _) _
  have w := Rule.fundamental (R := classified s t) a
    (s := KSub.identity) (t := KSub.identity) aux
  rw [Con.sub_id] at w
  exact w

end TLCA12.Offset.Pattern.Parameter
