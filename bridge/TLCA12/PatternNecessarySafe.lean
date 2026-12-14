import TLCA12.PatternSolution

/-! A link preserves the normal form at shifted powers once both powers
are large enough. A descent then strictly decreases its height. There
is no assumption about how height changes under substitution. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph
open Spine
variable {G : Graph V} {x y z a b c d : V} {k l : Int}
variable {A : V → Ty K} {s t : KSub K K}

namespace Observe

theorem arr (u : KSub K K) (n : Nat) (a b : Ty K) :
    iterate u n (.arr a b) = .arr (iterate u n a) (iterate u n b) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Con.sub u) ih

theorem conv (u : KSub K K) (n : Nat) {a b : Ty K} (h : a.Conv b) :
    (iterate u n a).Conv (iterate u n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.sub u

theorem swap (c : Commute s t) (n : Nat) (a : Ty K) :
    ((iterate s n a).sub t).Conv (iterate s n (a.sub t)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (c _).trans (ih.sub s)

theorem powers (c : Commute s t) {p q : Ty K}
    (h : (p.sub s).Conv (q.sub t)) (m n : Nat) :
    (iterate t n (iterate s (m+1) p)).Conv
      (iterate t (n+1) (iterate s m q)) := by
  have u := conv t n ((conv s m h).trans (swap c m q).symm)
  rw [iterate_sub s,iterate_sub t] at u
  exact u

noncomputable def atPower (A : V → Ty K) (s t : KSub K K) (x : V) (i j : Int) : Ty K :=
  nf (iterate t j.toNat (iterate s i.toNat (A x)))

theorem fork (h : (A x).Conv (.arr (A a) (A b))) (s t : KSub K K) (i j : Int) :
    atPower A s t x i j = .arr (atPower A s t a i j) (atPower A s t b i j) := by
  have e := nf_eq (conv t j.toNat (conv s i.toNat h))
  rw [arr,arr,nf_arr] at e
  exact e

def Event (A : V → Ty K) (s t : KSub K K) (R : Ty K → Ty K → Prop)
    (x : V) (k : Int) (y : V) :=
  ∃ n : Int, ∀ i j : Int, n ≤ i → n ≤ j →
    R (atPower A s t x i j) (atPower A s t y (i-k) (j+k))

theorem chain {R S T : Ty K → Ty K → Prop}
    (h : Event A s t R x k y) (g : Event A s t S y l z)
    (f : ∀ {a b c}, R a b → S b c → T a c) : Event A s t T x (k+l) z := by
  obtain ⟨m,mh⟩ := h
  obtain ⟨n,nh⟩ := g
  refine ⟨max m (max (n+k) (n-k)),fun i j hi hj => ?_⟩
  have e := nh (i-k) (j+k) (by omega) (by omega)
  rw [show i-k-l = i-(k+l) by omega, show j+k+l = j+(k+l) by omega] at e
  exact f (mh i j (by omega) (by omega)) e

theorem rev (h : Event A s t Eq x k y) : Event A s t Eq y (-k) x := by
  obtain ⟨n,nh⟩ := h
  refine ⟨max (n-k) (n+k),fun i j h g => ?_⟩
  have e := nh (i- -k) (j+ -k) (by omega) (by omega)
  rw [show i- -k-k = i by omega, show j+ -k+k = j by omega] at e
  exact e.symm

theorem link (e : Commute s t)
    (f : ∀ ⦃x a b⦄, G.fork x a b → (A x).Conv (.arr (A a) (A b)))
    (g : ∀ ⦃x y⦄, G.ask x y → ((A x).sub s).Conv ((A y).sub t))
    (h : G.Link x k y) : Event A s t Eq x k y := by
  induction h with
  | same => exact ⟨0,fun i j _ _ => by simp⟩
  | edge h =>
    refine ⟨1,fun i j hi hj => ?_⟩
    unfold atPower
    rw [show i.toNat = (i-1).toNat + 1 by omega,
      show (j+1).toNat = j.toNat + 1 by omega]
    exact nf_eq (powers e (g h) _ _)
  | rev _ ih => exact rev ih
  | add _ _ ih jh => exact chain ih jh (fun h g => h.trans g)
  | left _ p q ih =>
    obtain ⟨n,nh⟩ := ih
    refine ⟨n,fun i j hi hj => ?_⟩
    have u := nh i j hi hj
    rw [fork (f p),fork (f q)] at u
    exact (Con.arr.inj u).1
  | right _ p q ih =>
    obtain ⟨n,nh⟩ := ih
    refine ⟨n,fun i j hi hj => ?_⟩
    have u := nh i j hi hj
    rw [fork (f p),fork (f q)] at u
    exact (Con.arr.inj u).2

def Taller (a b : Ty K) := Spine.height b < Spine.height a

theorem down (e : Commute s t)
    (f : ∀ ⦃x a b⦄, G.fork x a b → (A x).Conv (.arr (A a) (A b)))
    (g : ∀ ⦃x y⦄, G.ask x y → ((A x).sub s).Conv ((A y).sub t))
    (h : G.Down x k y) : Event A s t Taller x k y := by
  induction h with
  | left p | right p =>
    refine ⟨0,fun i j _ _ => ?_⟩
    unfold Taller
    rw [Int.sub_zero,Int.add_zero,fork (f p),Spine.height]
    omega
  | pre p _ ih => exact chain (link e f g p) ih (fun r v => r ▸ v)
  | post _ p ih => exact chain ih (link e f g p) (fun r v => v ▸ r)
  | add _ _ ih jh => exact chain ih jh (fun r v => Nat.lt_trans v r)

end Observe

theorem Solution.safe {r : Nat} (h : G.Solution r) : G.Safe := by
  obtain ⟨K,A,s,t,_,_,_,_,e,f,g⟩ := h
  intro x bad
  obtain ⟨n,nh⟩ := Observe.down e f g bad
  have u := nh n n (Int.le_refl _) (Int.le_refl _)
  rw [Int.sub_zero,Int.add_zero] at u
  exact Nat.lt_irrefl _ u

end Graph
end TLCA12.Offset.Pattern
