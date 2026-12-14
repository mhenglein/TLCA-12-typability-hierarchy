import TLCA12.WalkCertReserve

/-! Iteration without a final substitution. Three assignments suffice
to detect when a first-order response has become independent of the
ambient assignment. The third assignment is arbitrary. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response
open FomegaCollapse Spine
variable {K V : List Kind} {k : Kind}

structure Test where
  rel : Nat → Nat → Nat → Prop
  base : rel 0 0 0
  succ : ∀ {x y z}, rel x y z → rel (x+1) (y+1) (z+1)

def Test.lift (t : Test) : (k : Kind) → Dom k → Dom k → Dom k → Prop
  | .star,a,b,c => t.rel a b c
  | .arr i j,f,g,h => ∀ ⦃a b c⦄, t.lift i a b c → t.lift j (f a) (g b) (h c)

theorem Test.zeros (t : Test) (k : Kind) : t.lift k (zero k) (zero k) (zero k) := by
  induction k with
  | star => exact t.base
  | arr i j _ ih => exact fun ⦃_ _ _⦄ _ => ih

theorem Test.under (t : Test) {ρ τ υ : Assignment K}
    (e : ∀ ⦃i⦄ (x : KVar K i), t.lift i (ρ x) (τ x) (υ x))
    {a b c : Dom k} (h : t.lift k a b c) :
    ∀ ⦃i⦄ (x : KVar (k :: K) i), t.lift i (bind ρ a x) (bind τ b x) (bind υ c x) := by
  intro i x
  cases x with
  | top => exact h
  | old x => exact e x

theorem Test.eval (t : Test) (A : Con K k) {ρ τ υ : Assignment K}
    (e : ∀ ⦃i⦄ (x : KVar K i), t.lift i (ρ x) (τ x) (υ x)) :
    t.lift k (Spine.eval A ρ) (Spine.eval A τ) (Spine.eval A υ) := by
  induction A with
  | var x => exact e x
  | ap _ _ ih jh => exact ih e (jh e)
  | lam _ ih => exact fun ⦃_ _ _⦄ h => ih (t.under e h)
  | arr _ _ _ ih => exact t.succ (ih e)
  | all i _ ih => exact ih (t.under e (t.zeros i))

def probe : Test :=
  ⟨fun x y z => x = y ∨ x = z,.inl rfl,fun e => e.imp (congrArg Nat.succ) (congrArg Nat.succ)⟩

def close (d : Nat) : Test :=
  ⟨fun x y _ => x ≤ y+d,Nat.zero_le _,fun e => by omega⟩

theorem at_zero (k : Kind) (f : Dom k) : probe.lift k (zero k) (zero k) f := by
  induction k with
  | star => exact Or.inl rfl
  | arr i j _ ih => exact fun ⦃_ _ _⦄ _ => ih _

def Args : Kind → Type
  | .star => Unit
  | .arr i j => Dom i × Args j

def read : (k : Kind) → Dom k → Args k → Nat
  | .star,x,_ => x
  | .arr _ j,f,a => read j (f a.1) a.2

theorem ext {f g : Dom k} (e : ∀ a, read k f a = read k g a) : f = g := by
  induction k with
  | star => exact e ()
  | arr i j _ ih => exact funext fun x => ih (fun a => e (x,a))

theorem ground {i : Kind} (e : (i.arr k).order ≤ 1) : i = .star ∧ k.order ≤ 1 := by
  cases i <;> simp [Kind.order] at * <;> omega

theorem inspect (l : k.order ≤ 1) {f g h : Dom k} (e : probe.lift k f g h) (a b : Args k) :
    read k f a = read k g b ∨ read k f a = read k h a := by
  induction k with
  | star => exact e
  | arr i j _ ih =>
    obtain ⟨rfl,u⟩ := ground l
    exact ih u (e (a := a.1) (b := b.1) (c := a.1) (Or.inr rfl)) a.2 b.2

def Flat (k : Kind) (f : Dom k) := ∀ a b, read k f a = read k f b

/-- A nonconstant observation at zero is already the final function. -/
theorem stable (A : Con K k) (l : k.order ≤ 1)
    (h : ¬Flat k (eval A (zeros K))) (ρ : Assignment K) :
    eval A (zeros K) = eval A ρ := by
  apply ext
  intro a
  have u := probe.eval A (ρ := zeros K) (τ := zeros K) (υ := ρ)
    (fun ⦃i⦄ x => at_zero i (ρ x))
  apply Classical.byContradiction
  intro ne
  exact h fun b c => ((inspect l u a b).resolve_right ne).symm.trans
    ((inspect l u a c).resolve_right ne)

def empty : (k : Kind) → Args k
  | .star => ()
  | .arr i j => (zero i,empty j)

theorem flat_close {f g : Dom k} (u : Flat k f) (v : Flat k g)
    {d : Nat} (h : read k f (empty k) ≤ d) : (close d).lift k f g g := by
  induction k with
  | star => exact Nat.le_trans h (Nat.le_add_left ..)
  | arr i j _ ih =>
    intro a b c _
    have aux (x : Dom i) : g x = g b := ext fun p => v (x,p) (b,p)
    rw [aux c]
    apply ih (f := f a) (g := g b) (fun p q => u (a,p) (a,q)) (fun p q => v (b,p) (b,q))
    exact Nat.le_trans (Nat.le_of_eq (u (a,empty j) _)) h

end TLCA12.Offset.Pattern.WalkRay.Response
