import TLCA12.ParameterRelation

/-! Iterate the two substitutions in a fixed order. Only an observation
of an actual proper type needs to interchange iterations. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine
variable {K V : List Kind} {i j k : Kind}
open Scheme SpanTest
variable {s t : KSub K K}

def walk (s t : KSub K K) (a : Con K k) (p q : Nat) :=
  iterate t q (iterate s p a)

def act (u : KSub K K) (ρ : Assignment K) : Assignment K :=
  fun ⦃_⦄ x => eval (u x) ρ

def run (u : KSub K K) : Nat → Assignment K → Assignment K
  | 0, ρ => ρ
  | p+1, ρ => run u p (act u ρ)

def env (s t : KSub K K) (p q : Nat) (ρ : Assignment K) :=
  run s p (run t q ρ)

theorem eval_iterate (u : KSub K K) (a : Con K k) (p : Nat) (ρ : Assignment K) :
    eval (iterate u p a) ρ = eval a (run u p ρ) := by
  induction p generalizing ρ with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ,eval_sub _ u (act u ρ) ρ (fun ⦃_⦄ _ => rfl),run,ih]

theorem eval_walk (s t : KSub K K) (a : Con K k) (p q : Nat) (ρ : Assignment K) :
    eval (walk s t a p q) ρ = eval a (env s t p q ρ) := by
  rw [walk,eval_iterate,eval_iterate,env]

theorem iter_add (s : KSub K K) (a : Con K k) (i j : Nat) :
    iterate s j (iterate s i a) = iterate s (i+j) a := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (Con.sub s) ih

theorem iter_ap (s : KSub K K) (f : Con K (.arr i j)) (a : Con K i) (n : Nat) :
    iterate s n (f.ap a) = (iterate s n f).ap (iterate s n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ,ih,Con.sub];rfl

theorem walk_ap (s t : KSub K K) (f : Con K (.arr i j)) (a : Con K i) (p q : Nat) :
    walk s t (f.ap a) p q = (walk s t f p q).ap (walk s t a p q) := by
  rw [walk,iter_ap,iter_ap];rfl

theorem commute_iter (h : Commute s t) (a : Ty K) (m n : Nat) :
    (iterate s m (iterate t n a)).Conv (iterate t n (iterate s m a)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact (Graph.Observe.swap h m _).symm.trans (ih.sub t)

theorem walk_walk (h : Commute s t) (a : Ty K) (p q m n : Nat) :
    (walk s t (walk s t a p q) m n).Conv (walk s t a (p+m) (q+n)) := by
  have e := Graph.Observe.conv t n (commute_iter h (iterate s p a) m q)
  rw [iter_add,iter_add] at e
  exact e

end TLCA12.Offset.Pattern.Parameter
