import FrontierResearch.Lowering.NestSpec

namespace FrontierResearch.Lowering.NestLink
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open BatchInput SubjectPreservation

/-- In the mixed case the inner result may mention both unary constructors.
At F = const ⊥ the last alternative becomes ⊥ → ⊥ after specialization.
At F = id it becomes a family with arbitrary domain. -/
def Link (r : Ty) : Prop :=
  r = bottom ∨ r = .arr bottom bottom ∨
  (∃ t, r = .all .star (.arr (.var 0) t)) ∨
  (∃ t, r = .all .star (.arr (.app (.var 2) (.var 0)) t) ∧
    (t = bottom ∨ ∃ a, t = .app (.var 2) a))

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private abbrev fam (t : Ty) := Ty.all .star (.arr (.var 0) t)

private def Input (g : List Ty) (v : Term) :=
  F1.HasType [] g v (.arr bottom bottom) ∨ ∃ a, F1.HasType [] g v (fam a)

private theorem at_const (h : F1.HasType [] g v
    (.all .star (.arr (.app (.abs .star bottom) (.var 0)) t)))
    (result : t = bottom ∨ ∃ a, t = .app (.abs .star bottom) a) :
    Input g v := by
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have cv : F1.Conv [.star] .star t bottom := by
    rcases result with rfl | ⟨a,rfl⟩
    · exact .refl kb
    · cases F1.Boundary.typing_is_proper h with
      | all ty => cases ty with
        | arr _ kt => cases kt with
          | app _ k => exact .beta kb k kb
  have f : F1.Conv [.star] .star (.app (.abs .star bottom) (.var 0)) bottom :=
    .beta kb ka kb
  have mono := F1.HasType.conv h (.all (.arr f cv)) (.all (.arr kb kb))
  exact .inl (.inst mono kb)

private theorem at_id (h : F1.HasType [] g v
    (.all .star (.arr (.app (.abs .star (.var 0)) (.var 0)) t))) :
    Input g v := by
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have cv : F1.Conv [.star] .star (.app (.abs .star (.var 0)) (.var 0)) (.var 0) :=
    .beta (.var rfl) ka ka
  cases F1.Boundary.typing_is_proper h with
  | all ty => cases ty with
    | arr _ kt => exact .inr ⟨_,.conv h (.all (.arr cv (.refl kt))) (.all (.arr ka kt))⟩

private theorem next (alt : F = Ty.abs .star bottom ∨ F = Ty.abs .star (.var 0))
    (link : Link r) (h : F1.HasType [] g v
      (instantiate (r.subst (liftSub (fun | 0 => F | n+1 => .var n))) G)) :
    Input g v := by
  rcases link with rfl | rfl | ⟨t,rfl⟩ | ⟨t,rfl,last⟩
  · exact .inl (.inst h (.arr kb kb))
  · exact .inl h
  · exact .inr ⟨_,h⟩
  rcases alt with rfl | rfl
  · apply at_const h
    rcases last with rfl | ⟨a,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩
  · exact at_id h

theorem mixed_all (h : F1.HasType [] (context n) m (.arr bottom bottom) ∨
      ∃ a, F1.HasType [] (context n) m (.all .star (.arr (.var 0) a)))
    (link : Link r) : Iterates n (.all unary (.all unary (.arr mixed r))) m := by
  intro f fn k
  refine iterate (Input (.all unary (.all unary (.arr mixed r)) :: context n)) ?_ ?_ k
  · rcases h with mono | ⟨a,poly⟩
    · exact .inl (typing_weaken_head mono _)
    · exact .inr ⟨a,typing_weaken_head poly _⟩
  · intro v arg
    obtain ⟨F,G,alt,res⟩ := call_mixed fn arg
    exact ⟨next alt link res,_,res⟩

theorem fixed_all (h : F1.HasType [] (context n) m (.arr bottom a))
    (link : r = bottom ∨ ∃ t, r = .arr bottom t) :
    Iterates n (.all .star (.arr fixed r)) m := by
  intro f fn k
  refine iterate (fun v => ∃ t, F1.HasType [] (.all .star (.arr fixed r) :: context n)
      v (.arr bottom t)) ⟨a,typing_weaken_head h _⟩ ?_ k
  rintro v ⟨t,ht⟩
  have res := call_fixed fn ht
  refine ⟨?_,_,res⟩
  rcases link with rfl | ⟨t,rfl⟩
  · exact ⟨bottom,.inst res (.arr kb kb)⟩
  · exact ⟨_,res⟩

theorem flexible_all (h : F1.HasType [] (context n) m (.all .star (.arr (.var 0) a)))
    (link : r = bottom ∨ ∃ t, r = .all .star (.arr (.var 0) t)) :
    Iterates n (.all unary (.arr flexible r)) m := by
  intro f fn k
  refine iterate (fun v => ∃ t, F1.HasType [] (.all unary (.arr flexible r) :: context n)
      v (fam t)) ⟨a,typing_weaken_head h _⟩ ?_ k
  rintro v ⟨t,ht⟩
  obtain ⟨_,res⟩ := call_flexible fn ht
  refine ⟨?_,_,res⟩
  rcases link with rfl | ⟨t,rfl⟩
  · exact ⟨.var 0,.inst res (.all (.arr (.var rfl) (.var rfl)))⟩
  · exact ⟨_,res⟩

end FrontierResearch.Lowering.NestLink
