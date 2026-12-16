import TLCA12.ParameterOuter

/-! Parallel reduction leaves a variable at the head of a neutral
application. Confluence therefore separates it from a lambda. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

inductive Rigid : {k : Kind} → Con V k → Prop where
  | var {k : Kind} (x : KVar V k) : Rigid (.var x)
  | ap {i j : Kind} {f : Con V (.arr i j)} {a : Con V i} : Rigid f → Rigid (f.ap a)

theorem Rigid.step {a b : Con V k} (u : Rigid a) (h : a.Par b) : Rigid b := by
  induction h with
  | var => exact u
  | ap _ _ ih _ =>
    cases u with
    | ap z => exact .ap (ih z)
  | lam => cases u
  | all => cases u
  | arr => cases u
  | beta =>
    cases u with
    | ap z => cases z

theorem Rigid.steps {a b : Con V k} (u : Rigid a) (h : a.Steps b) : Rigid b := by
  induction h with
  | refl => exact u
  | tail _ v ih => exact ih.step v

theorem Rigid.no_lam {a : Con V (.arr i j)} (u : Rigid a) (b : Con (i :: V) j) :
    ¬ (Con.lam b).Conv a := by
  intro e
  obtain ⟨z,v,w⟩ := e.join
  have h : ∃ c, z = .lam c := by
    clear w e
    induction v with
    | refl => exact ⟨_,rfl⟩
    | tail _ p ih =>
      obtain ⟨c,rfl⟩ := ih
      cases p
      exact ⟨_,rfl⟩
  obtain ⟨c,rfl⟩ := h
  have := u.steps w
  cases this

def High (r : Nat) : Kind → Prop
  | .star => True
  | .arr i j => r ≤ (Kind.arr i j).order ∧ High r j

theorem High.agree {a b : Con V k} (h : High r k) (t : Test k a b) :
    Agree r k a b := by
  induction k generalizing V with
  | star => exact t
  | arr i j _ ih =>
    exact ⟨fun l => (Nat.not_lt_of_ge h.1 l).elim,fun s x => ih h.2 (t s x)⟩

theorem necessary {a : Con V k} (u : Rigid a) (e : Agree r k (outer k a) a) :
    High r k := by
  induction k with
  | star => trivial
  | arr i j _ ih =>
    refine ⟨Nat.le_of_not_lt (fun l => u.no_lam _ (e.low l)),?_⟩
    have v := (Agree.exactness (r := r) (outer_ap a (blank V i)).symm).trans (e.ap _)
    exact ih (.ap u) v

end TLCA12.Offset.Pattern.Parameter.Sight
