import TLCA12.ParameterQuota

/-! At order two, each operand has order at most one. This permits
charging it once before it is pushed, regardless of its later uses. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {v : KSub V K} {q : Args K j i}

theorem Quota.push {a : Con (k :: V) i} {b : Con K k}
    (g : Quota s t a (addArg v b) q) :
    Quota s t (.lam a) v (.push b q) := by
  obtain ⟨E,r,w⟩ := g
  refine ⟨E,r,?_⟩
  intro D sub u h p m
  cases m with
  | @push _ _ x _ p _ l z a' =>
    have y := w sub (h.extend l z) a'
    apply y.conv
    apply Args.conv
    rw [Con.sub,← plug a u x]
    exact (Con.Conv.beta _ _).symm

theorem Quota.lam {a : Con (.star :: V) i}
    (g : Quota s t a (addArg v (blank K .star)) (.nil : Args K i i)) :
    Quota s t (.lam a) v (.nil : Args K (.arr .star i) (.arr .star i)) := by
  obtain ⟨E,r,w⟩ := g
  refine ⟨E,r,?_⟩
  intro D sub u h p m
  cases m
  intro x z
  have f : Forest s t D x := z
  have y := w sub (h.extend (f.root.link _) z) .nil
  apply y.conv
  rw [Args.run,Args.run,Con.sub,← plug a u x]
  exact (Con.Conv.beta _ _).symm

theorem quota (h : Commute s t) (a : Con V i) (ok : a.Fits 2)
    (v : KSub V K) (q : Args K j i) (l : j.order ≤ 1) : Quota s t a v q := by
  induction a generalizing j with
  | var x => exact Quota.var h x l
  | all i a =>
    cases q
    exact Quota.all h a
  | arr a b p z =>
    cases q
    exact .arr (p ok.1 v .nil l) (z ok.2 v .nil l)
  | @ap V i k f a ih ia =>
    have d : i.order ≤ 1 := Nat.le_of_succ_le_succ (Nat.max_le.mp ok.1.order).1
    exact .ap (ih ok.1 v _ l) (ia ok.2 v .nil d)
  | @lam V i k a p =>
    cases q with
    | nil =>
      have d : i.order = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.max_le.mp l).1)
      obtain rfl := Arity.ground d
      exact .lam (p ok.2 _ .nil (Nat.max_le.mp l).2)
    | push b q => exact .push (p ok.2 _ q l)

theorem forest (h : Commute s t) {A : Ty K} (ok : A.Fits 2) :
    ∃ D, D.length ≤ leaves A ∧ Forest s t D A := by
  obtain ⟨E,l,w⟩ := quota h A ok KSub.identity (.nil : Args K .star .star) (Nat.zero_le _)
  have y := w (D := E) (fun _ e => e) (id_inputs s t E) .nil
  rw [Args.run,Con.sub_id] at y
  exact ⟨E,l,y⟩

end TLCA12.Offset.Pattern.Parameter.Raw
