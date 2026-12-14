import TLCA12.SpanTestSpell

/-! Allocate a finite prefix of fresh parameters. Unlisted names may all denote one closed type. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

def kinds (xs : List X) := xs.map (fun _ => Kind.star)

theorem kinds.bound (xs : List X) : Bounded 0 (kinds xs) := by
  intro j h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_refl _

open Classical in
noncomputable def slot (P : List Kind) : (xs : List X) → X → Ty (kinds xs ++ P)
  | [],_ => defaultTy _
  | x::xs,y => if x = y then .var .top else (slot P xs y).ren KRen.wk

theorem slot.ok (P : List Kind) (xs : List X) (y : X) : (slot P xs y).Fits 0 := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [slot]
    split
    · exact Nat.le_refl _
    · exact ih.ren _

theorem slot.keep (d : KSub P P) (xs : List X) (y : X) :
    (slot P xs y).sub (extend d (kinds xs)) = slot P xs y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [slot]
    split
    · rfl
    · have a := congrArg (Con.ren (KRen.wk (j := .star))) ih
      rw [Con.sub_ren] at a
      erw [Con.ren_sub]
      exact a

def fill (tail : KSub P W) (b : X → Ty W) :
    (xs : List X) → KSub (kinds xs ++ P) W
  | [],_,z => tail z
  | x::_,_,.top => b x
  | _::xs,_,.old z => fill tail b xs z

theorem fill.fits {tail : KSub P W} {b : X → Ty W} (t : KSub.Fits 0 tail)
    (h : ∀ x, (b x).Fits 0) (xs : List X) : KSub.Fits 0 (fill tail b xs) := by
  induction xs with
  | nil => exact t
  | cons x xs ih =>
    intro j y e
    cases y with
    | top => exact h x
    | old z => exact ih z e

theorem fill.outerVar (tail : KSub P W) (b : X → Ty W) (xs : List X) (y : KVar P i) :
    fill tail b xs (outer P (kinds xs) y) = tail y := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem fill.atSlot (tail : KSub P W) (b : X → Ty W) {xs : List X} {x : X} (e : x ∈ xs) :
    (slot P xs x).sub (fill tail b xs) = b x := by
  induction xs with
  | nil => cases e
  | cons y xs ih =>
    rw [slot]
    split
    · rename_i h; subst y; rfl
    · rename_i h
      erw [Con.ren_sub]
      exact ih ((List.mem_cons.mp e).resolve_left (Ne.symm h))

end TLCA12.Offset.SpanTest
