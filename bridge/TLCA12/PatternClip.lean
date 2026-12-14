import TLCA12.PatternFlat

/-! Retain only names in a finite set of obligations. The other names
denote the closed type ∀X.X. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

abbrev Index (xs : List V) := {v // v ∈ xs}

open Classical in
noncomputable def clip (xs : List V) (a : Shape V) : Shape (Index xs) :=
  a.fold .base .arr (fun v => if h : v ∈ xs then .var ⟨v,h⟩ else .base)

open Classical in
noncomputable def pad (p : Index xs → Ty K) (v : V) : Ty K :=
  if h : v ∈ xs then p ⟨v,h⟩ else defaultTy K

theorem pad.atIndex (p : Index xs → Ty K) (v : Index xs) : pad p v.val = p v := by
  simp [pad,v.property]

theorem pad.ok {r : Nat} {p : Index xs → Ty K} (h : ∀ v, (p v).Fits r)
    (v : V) : (pad p v).Fits r := by
  rw [pad]
  split
  · exact h _
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem clip.ok (p : Index xs → Ty K) (s : KSub K W) (a : Shape V) :
    (clip xs a).fold (defaultTy W) Con.arr (fun w => (p w).sub s) =
    a.fold (defaultTy W) Con.arr (fun w => (pad p w).sub s) := by
  unfold clip
  induction a with
  | base => rfl
  | var v =>
    rw [Shape.fold,Shape.fold,pad]
    split <;> rfl
  | arr a b i j => rw [Shape.fold,Shape.fold,i,j,Shape.fold]

theorem clip.all {P : V → Prop} {a : Shape V} (h : a.All P) :
    (clip xs a).All (fun v => P v.val) := by
  unfold clip
  refine Shape.All.fold h (fun _ _ x y => ⟨x,y⟩) trivial ?_
  intro v hv
  split
  · exact hv
  · trivial

end TLCA12.Offset.Pattern
