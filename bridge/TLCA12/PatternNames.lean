import TLCA12.PatternCode

/-! Name the operations by constructors of one fixed kind. Repeated
entries of the list receive identical images. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {r : Nat} {xs : List V}

def env (i : Kind) (xs : List V) := xs.map (fun _ => i)

theorem env.ok (xs : List V) (d : i.order ≤ r) : Bounded r (env i xs) := by
  intro j h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact d

def groundAt (K : List Kind) : (j : Kind) → Con K j
  | .star => defaultTy K
  | .arr a b => .lam (groundAt (a :: K) b)

open Classical in
noncomputable def name (i : Kind) : (xs : List V) → V → Con (env i xs) i
  | [],_ => groundAt _ _
  | x::xs,v => if x = v then .var .top else (name i xs v).ren KRen.wk

def put (b : V → Con W i) : (xs : List V) → KSub (env i xs) W
  | [],_,z => nomatch z
  | v::_,_,.top => b v
  | _::xs,_,.old z => put b xs z

theorem put.ok {b : V → Con W i} (h : ∀ v, (b v).Fits r) (xs : List V) :
    KSub.Fits r (put b xs) := by
  induction xs with
  | nil => intro j z; cases z
  | cons v xs ih =>
    intro j z e
    cases z with
    | top => exact h v
    | old z => exact ih z e

theorem name.ok (d : i.order ≤ r) {v : V} (h : v ∈ xs) : (name i xs v).Fits r := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [name]
    split
    · exact d
    · rename_i e
      exact (ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))).ren _

theorem name.sub (b : V → Con W i) {v : V} (h : v ∈ xs) :
    (name i xs v).sub (put b xs) = b v := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [name]
    split
    · rename_i e; subst x; rfl
    · rename_i e
      erw [Con.ren_sub]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

theorem put.square {b c : V → Con K i} {s t : KSub K W}
    (h : ∀ v, (b v).sub t = (c v).sub s) (xs : List V) {j : Kind} (x : KVar (env i xs) j) :
    (put b xs x).sub t = (put c xs x).sub s := by
  induction xs with
  | nil => cases x
  | cons v xs ih =>
    cases x with
    | top => exact h v
    | old z => exact ih z

end TLCA12.Offset.Pattern
