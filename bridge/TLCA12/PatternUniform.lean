import TLCA12.PatternUnary

/-! Exact factorization when every hole has the same name. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}
namespace Unary
variable {x : X} {U W' : Ty K}

def Common (x : X) (ps : Pairs X) :=
  ∀ a b, (a,b) ∈ ps → Only x a ∧ Only x b

def Factor (x : X) (ps : Pairs X) :=
  ∃ c : Form X, Only x c ∧
    ((∀ a b, (a,b) ∈ ps → plug c a = b) ∨ (∀ a b, (a,b) ∈ ps → plug c b = a))

theorem norm (h : Only x a) (f : X → Ty K) (s : KSub K K) :
    Spine.nf ((a.read f).sub s) = atType (Spine.nf ((f x).sub s)) a := by
  induction a with
  | hole y =>
    change x = y at h
    subst y
    rfl
  | arr a b i j =>
    rw [Form.read,Con.sub,Spine.nf_arr,i h.1,j h.2]
    rfl

theorem forced (c : Common x ps) (h : Solvable ps r) : Factor x ps := by
  obtain ⟨K,f,s,t,_,_,_,_,_,u⟩ := h
  let A := Spine.nf ((f x).sub s)
  let B := Spine.nf ((f x).sub t)
  have g (a b) (e : (a,b) ∈ ps) : atType A a = atType B b := by
    have d := Spine.nf_eq (u _ _ e)
    rw [norm (c _ _ e).1,norm (c _ _ e).2] at d
    exact d
  have somePair : (∃ a b, (a,b) ∈ ps) ∨ ps = [] := by
    cases ps with
    | nil => exact Or.inr rfl
    | cons p ps => exact Or.inl ⟨p.1,p.2,List.mem_cons_self⟩
  rcases somePair with ⟨a,b,e⟩|e
  · rcases comparable (c _ _ e).1 (c _ _ e).2 (g _ _ e) with ⟨q,p,d⟩|⟨q,p,d⟩
    · refine ⟨q,p,Or.inl ?_⟩
      intro l m u
      apply inject (U := B) (retains p l) (c _ _ u).2
      rw [← comp,← d]
      exact g _ _ u
    · refine ⟨q,p,Or.inr ?_⟩
      intro l m u
      apply inject (U := A) (retains p m) (c _ _ u).1
      rw [← comp,← d]
      exact (g _ _ u).symm
  · subst ps
    exact ⟨.hole x,rfl,Or.inl (by simp)⟩

end Unary

end Pairs
end TLCA12.Offset.Pattern
