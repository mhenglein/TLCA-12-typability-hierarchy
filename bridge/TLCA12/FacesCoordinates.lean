import FomegaCollapse

/-! A finite context of binary variables suffices for any finite set
of observations. After selecting a face, read all remaining coordinates
at the left projection. The bound concerns free coordinates only. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Target

namespace Coordinates

inductive Space (n : Nat) : World where
  | ground : Space n 0
  | choice (i : Fin n) : Space n 2

def env (n : Nat) : Target.Env (Space n) :=
  ⟨.ground,fun i => if h : i < n then .inr (.choice ⟨i,h⟩) else .inl false⟩

def bit (u : Dim) (i : Nat) : Bool :=
  match u i with
  | .inl b => b
  | .inr _ => false

def selected (n : Nat) (u : Dim) : Target.Env OnlyBase :=
  ⟨.b,fun i => .inl (if i < n then bit u i else false)⟩

def pick (n : Nat) (u : Dim) : Sub (Space n) OnlyBase
  | _, .ground => Tpl.atom .b
  | _, .choice i => Pick.tpl (.inl (bit u i.val))

theorem natural (n : Nat) (u : Dim) : Target.Env.Rel (pick n u) (env n) (selected n u) := by
  refine ⟨rfl,fun i => ?_⟩
  by_cases h : i < n
  · simp only [env,selected,dite_eq_left h,ite_eq_left h]; rfl
  · simp only [env,selected,dite_eq_right h,ite_eq_right h]; rfl

theorem specializes {n : Nat} (u : Dim) (k : Nat) (t : Tree) (h : support t ≤ n) :
    (eval k t (env n)).sub (pick n u) = eval k (t.act u) initial := by
  rw [eval_act,eval_natural k t (natural n u)]
  apply eval_agree
  refine ⟨rfl,?_⟩
  intro i hi
  simp only [selected,ite_eq_left (Nat.lt_of_lt_of_le hi h),Target.Env.pre,bit]
  cases u i <;> rfl

def kinds : Nat → List Kind
  | 0 => [.star]
  | n+1 => arity 2 :: kinds n

def ground : (n : Nat) → KVar (kinds n) .star
  | 0 => .top
  | n+1 => .old (ground n)

def choice : (n : Nat) → Fin n → KVar (kinds n) (arity 2)
  | 0 => Fin.elim0
  | n+1 => Fin.cases .top (fun i => .old (choice n i))

def names (n : Nat) : Names (Space n) (kinds n)
  | _, .ground => ground n
  | _, .choice i => choice n i

def images : (n : Nat) → (Nat → Bool) → KSub (kinds n) [.star]
  | 0, _ => KSub.identity
  | n+1, f => fun ⦃_⦄ x => match x with
    | .top => project _ (f 0)
    | .old y => images n (fun i => f (i+1)) y

theorem ground_image (n : Nat) (f : Nat → Bool) :
    images n f (ground n) = .var .top := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih _

theorem choice_image (n : Nat) (f : Nat → Bool) (i : Fin n) :
    images n f (choice n i) = project _ (f i.val) := by
  induction n generalizing f with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => f (j+1)) i

theorem images_fit (n : Nat) (f : Nat → Bool) : KSub.Fits 1 (images n f) := by
  induction n generalizing f with
  | zero => exact fun ⦃_⦄ _ h => h
  | succ n ih =>
    intro j x h
    change KVar (arity 2 :: kinds n) j at x
    cases x with
    | top =>
      change (project [.star] (f 0)).Fits 1
      cases f 0 <;> exact ⟨by decide,by decide,Nat.zero_le _⟩
    | old y => exact ih _ y h

def displayTree (n k : Nat) (t : Tree) := read (names n) (eval k t (env n))

theorem fits (n k : Nat) (t : Tree) : (displayTree n k t).Fits 1 := read_fits _ _

theorem face {n : Nat} (u : Dim) (k : Nat) (t : Tree) (h : support t ≤ n) :
    ((displayTree n k t).sub (images n (bit u))).Conv
      (read singletonNames (eval k (t.act u) initial)) := by
  rw [← specializes u k t h]
  apply read_sub
  intro j x
  cases x with
  | ground =>
    change Image singletonNames (Tpl.atom OnlyBase.b) (images n (bit u) (ground n))
    erw [ground_image]
    exact Image.atom (r := singletonNames) OnlyBase.b
  | choice i =>
    simp only [names,choice_image]
    exact Image.prj (bit u i.val)

end Coordinates
end TLCA12.Offset.Faces
