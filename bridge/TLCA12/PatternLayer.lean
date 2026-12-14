import TLCA12.PatternCompute

/-! Finite signed systems admit a solution at constructor order one
whenever dependencies can be levelled. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

def Solves (R : Rules V) (A : V → Ty K) (s : Bool → KSub K K) :=
  ∀ v, ((A v).sub (s (R.sign v))).Conv
    ((R.rhs v).fold (defaultTy K) Con.arr (fun w => (A w).sub (s (!R.sign v))))

def Realizes (R : Rules V) (r : Nat) :=
  ∃ (K : List Kind) (A : V → Ty K) (s : Bool → KSub K K),
    Bounded r K ∧ (∀ v, (A v).Fits r) ∧ (∀ b, KSub.Fits r (s b)) ∧
    Commute (s true) (s false) ∧ Solves R A s

namespace Rules

variable {R : Rules V} {l : V → Nat}

theorem shape {p q : V → Ty K} (a : Shape V) (h : ∀ x, (p x).Conv (q x)) :
    (a.fold (defaultTy K) Con.arr p).Conv (a.fold (defaultTy K) Con.arr q) := by
  induction a with
  | base => exact .refl _
  | var v => exact h v
  | arr a b i j => exact .arr i j

theorem one (ok : Levels R l) (fin : ∀ v, v ∈ xs) : Realizes R 1 := by
  refine ⟨Kinds xs,fun v => ty xs (value l v),R.subst l xs,kindsOk xs,
    fun v => ty.ok fin _,R.fits l fin,R.commutes l fin,?_⟩
  intro v
  have h := R.compute l fin (R.sign v) (value l v)
  have d := solve ok v
  unfold EqAt at d
  rw [d,Shape.through (ty xs) Con.arr (fun _ _ => rfl)] at h
  exact h.trans (shape _ (fun w => (R.compute l fin (!R.sign v) (value l w)).symm))

end Rules
end TLCA12.Offset.Pattern
