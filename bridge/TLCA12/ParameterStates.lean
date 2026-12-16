import TLCA12.ParameterParity

/-! Enumeration is used for a counting proof, never executed. -/
namespace TLCA12.Offset.Pattern.Parameter.Parity
open FomegaCollapse Spine Scheme SpanTest
variable {K V : List Kind} {s t : KSub K K} {i j : Kind} {n d : Nat}

variable {X Y : Type}

theorem flat_size (xs : List X) (f : X → List Y) (h : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

open Classical in
noncomputable def tables (z : Y) (ys : List Y) : List X → List (X → Y)
  | [] => [fun _ => z]
  | x::xs => ys.flatMap fun y => (tables z ys xs).map
      (fun f u => if u = x then y else f u)

theorem table_size (z : Y) (ys : List Y) (xs : List X) :
    (tables z ys xs).length = ys.length^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [tables,List.length_cons,Nat.pow_succ']
    exact flat_size _ _ (fun y => (List.length_map _).trans ih)

theorem table_all {ys : List Y} (z : Y) (h : ∀ y, y ∈ ys) (xs : List X) (f : X → Y) :
    ∃ g ∈ tables z ys xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,p,e⟩ := ih
    classical
    rw [tables]
    refine ⟨_,List.mem_flatMap.mpr ⟨f x,h _,List.mem_map.mpr ⟨g,p,rfl⟩⟩,?_⟩
    intro u t
    split
    · exact congrArg f (Eq.symm ‹_›)
    · exact e u ((List.mem_cons.mp t).resolve_left ‹_›)

def cells : Kind → Nat
  | .star => 2
  | .arr i j => cells j ^ cells i

theorem finite_model (j : Kind) :
    ∃ xs : List (Model j), xs.length = cells j ∧ ∀ x, x ∈ xs := by
  induction j with
  | star => exact ⟨List.finRange 2,List.length_finRange,List.mem_finRange⟩
  | arr i j a b =>
    obtain ⟨xs,p,h⟩ := a
    obtain ⟨ys,q,u⟩ := b
    refine ⟨tables (base j) ys xs,?_,?_⟩
    · exact (table_size (base j) ys xs).trans (by rw [p,q]; rfl)
    · intro f
      obtain ⟨g,v,w⟩ := table_all (base j) u xs f
      have e : g = f := funext fun x => w x (h _)
      exact e ▸ v

def states : List Kind → Nat
  | [] => 1
  | i::K => cells i * states K

theorem finite_states (K : List Kind) :
    ∃ xs : List (State K), xs.length = states K ∧ ∀ x, x ∈ xs := by
  induction K with
  | nil =>
    refine ⟨[nilState []],rfl,?_⟩
    intro x
    apply List.mem_singleton.mpr
    funext i v
    exact nomatch v
  | cons i K ih =>
    obtain ⟨xs,p,h⟩ := finite_model i
    obtain ⟨ys,q,g⟩ := ih
    refine ⟨xs.flatMap (fun x => ys.map (fun y => put y x)),?_,?_⟩
    · rw [states,← p,← q]
      exact flat_size _ _ (fun _ => List.length_map _)
    · intro x
      let y : State K := fun ⦃_⦄ v => x (.old v)
      apply List.mem_flatMap.mpr
      refine ⟨x .top,h _,List.mem_map.mpr ⟨y,g _,?_⟩⟩
      funext j v
      cases v <;> rfl

end TLCA12.Offset.Pattern.Parameter.Parity
