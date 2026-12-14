import TLCA12.SpanTestFaithful

/-! A context bounded by zero has only proper type variables. Enumerate them and extend a map to a kinded substitution. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

theorem varStar (h : Bounded 0 K) (x : KVar K i) : i = .star := by
  induction x with
  | top => exact atStar (h _ List.mem_cons_self)
  | old _ a => exact a (fun k e => h k (List.mem_cons_of_mem _ e))

theorem enumerate (h : Bounded 0 K) : ∃ xs : List (Var K), ∀ x, x ∈ xs := by
  induction K with
  | nil => exact ⟨[],fun x => by cases x⟩
  | cons i K ih =>
    obtain rfl := atStar (h i List.mem_cons_self)
    obtain ⟨xs,f⟩ := ih (fun k e => h k (List.mem_cons_of_mem _ e))
    refine ⟨.top :: xs.map KVar.old,fun x => ?_⟩
    cases x with
    | top => exact List.mem_cons_self
    | old y => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,f y,rfl⟩)

def assign (h : Bounded 0 K) (f : Var K → Ty W) : KSub K W := by
  intro j x
  obtain rfl := varStar h x
  exact f x

theorem assign.star (h : Bounded 0 K) (f : Var K → Ty W) (x : Var K) :
    assign h f x = f x := rfl

theorem assign.ok (h : Bounded 0 K) {f : Var K → Ty W} (ok : ∀ x, (f x).Fits 0) :
    KSub.Fits 0 (assign h f) := by
  intro j x e
  obtain rfl := atStar e
  exact ok x

end TLCA12.Offset.SpanTest
