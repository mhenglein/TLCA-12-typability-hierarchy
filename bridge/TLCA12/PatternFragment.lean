import TLCA12.PatternClip

/-! Every finite list of equations has one common realization. The
implicit name set may be infinite. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

def Fragment (R : Rules V) (r : Nat) :=
  ∀ xs : List V, ∃ (K : List Kind) (A : V → Ty K) (s : Bool → KSub K K),
    Bounded r K ∧ (∀ v, (A v).Fits r) ∧ (∀ b, KSub.Fits r (s b)) ∧
    Commute (s true) (s false) ∧
    ∀ v, v ∈ xs → ((A v).sub (s (R.sign v))).Conv
      ((R.rhs v).fold (defaultTy K) Con.arr (fun w => (A w).sub (s (!R.sign v))))

namespace Rules
variable {R : Rules V} {l : V → Nat} {r : Nat}

noncomputable def restrict (R : Rules V) (xs : List V) : Rules (Index xs) :=
  ⟨fun v => R.sign v.val,fun v => clip xs (R.rhs v.val)⟩

theorem fragment (h : ∀ xs, Realizes (R.restrict xs) r) : Fragment R r := by
  intro xs
  obtain ⟨K,A,s,d,f,g,c,u⟩ := h xs
  refine ⟨K,pad A,s,d,pad.ok f,g,c,?_⟩
  intro v hv
  let i : Index xs := ⟨v,hv⟩
  have q := u i
  change ((A i).sub (s (R.sign v))).Conv
    ((clip xs (R.rhs v)).fold (defaultTy K) Con.arr
      (fun w => (A w).sub (s (!R.sign v)))) at q
  rw [← pad.atIndex A i,clip.ok] at q
  exact q

theorem fragments (h : Levels R l) : Fragment R 1 := by
  apply fragment
  intro xs
  have l' : Levels (R.restrict xs) (fun v => l v.val) := fun v => clip.all (h v.val)
  exact one l' (xs := xs.attach) (List.mem_attach _)

theorem first (h : R.Flat) : Fragment R 0 := by
  apply fragment
  intro xs
  have a : (R.restrict xs).Flat := fun v => clip.all (h v.val)
  exact (R.restrict xs).zero a (xs := xs.attach) (List.mem_attach _)

end Rules
end TLCA12.Offset.Pattern
