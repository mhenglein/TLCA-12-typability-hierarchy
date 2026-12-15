import TLCA12.WalkCertPrefix
import TLCA12.WalkCertTwo

/-! Duplication constraints on arbitrary rooted levelled graphs.
Even before asking for one shared substitution, two paths to one
vertex must accumulate the same number of duplicate arrows. -/
namespace TLCA12.Offset.Pattern.Layered
open FomegaCollapse Scheme SpanTest Spine WalkRay
variable {V : Type}

inductive Path (R : V → Nat → V → Prop) (root : V) : V → Nat → Prop
  | start : Path R root root 0
  | step {x h d y} : Path R root x h → R x d y → Path R root y (h+d)

structure Net (V : Type) where
  root : V
  level : V → Nat
  edge : V → Nat → V → Prop
  start : level root = 0
  next : ∀ ⦃x d y⦄, edge x d y → level y = level x + 1
  reach : ∀ x, ∃ h, Path edge root x h

variable {G : Net V} {H : V → Nat}
variable {x y : V} {a b c : V × Nat} {d i j : Nat} {w : Int}

def Net.expand (G : Net V) : Graph (V × Nat) where
  fork x a b := ∃ v k, x = (v,k+1) ∧ a = (v,k) ∧ b = (v,k)
  ask x y := x.2 = 0 ∧ G.edge x.1 y.2 y.1

structure Potential (G : Net V) (H : V → Nat) : Prop where
  root : H G.root = 0
  step : ∀ ⦃x d y⦄, G.edge x d y → H y = H x + d

theorem along (p : Potential G H) (h : Path G.edge G.root x i) : H x = i := by
  induction h with
  | start => exact p.root
  | step _ l ih => rw [p.step l,ih]

theorem unique (p : Potential G H) {J : V → Nat} (q : Potential G J) : H = J := by
  funext x
  obtain ⟨_,t⟩ := G.reach x
  exact (along p t).trans (along q t).symm

def pos (H : V → Nat) (x : V × Nat) : Int := (H x.1 : Int) - x.2

theorem fork (H : V → Nat) (e : G.expand.fork a b c) :
    pos H b = pos H a + 1 ∧ pos H c = pos H a + 1 := by
  obtain ⟨v,k,rfl,rfl,rfl⟩ := e
  simp [pos]
  omega

theorem link (p : Potential G H) (e : G.expand.Link a w b) : pos H a = pos H b := by
  induction e with
  | same => rfl
  | edge e =>
    obtain ⟨t,u⟩ := e
    unfold pos
    rw [p.step u,t]
    omega
  | rev _ ih => exact ih.symm
  | add _ _ ih jh => exact ih.trans jh
  | left _ f g ih | right _ f g ih =>
    have := fork H f
    have := fork H g
    omega

theorem strict (p : Potential G H) (e : G.expand.Down a w b) : pos H a < pos H b := by
  induction e with
  | left f | right f => have := fork H f; omega
  | pre l _ h | post _ l h => have := link p l; omega
  | add _ _ h g => omega

theorem passes (p : Potential G H) : G.expand.Safe ∧ G.expand.Aligned :=
  ⟨fun _ h => Int.lt_irrefl _ (strict p h),
    fun ⦃_ _ _ _ _⦄ h => (Int.lt_irrefl _ (strict p h)).elim⟩

theorem weight (e : G.expand.Link a w b) :
    (G.level a.1 : Int) + w = G.level b.1 := by
  induction e with
  | same => omega
  | edge e => rw [G.next e.2]; omega
  | rev _ ih => omega
  | add _ _ ih jh => omega
  | left _ f g ih | right _ f g ih =>
    obtain ⟨_,_,rfl,rfl,rfl⟩ := f
    obtain ⟨_,_,rfl,rfl,rfl⟩ := g
    exact ih

theorem down_weight (e : G.expand.Down a w b) :
    (G.level a.1 : Int) + w = G.level b.1 := by
  induction e with
  | left f | right f => obtain ⟨_,_,rfl,rfl,rfl⟩ := f; exact Int.add_zero _
  | pre l _ h | post _ l h => have := weight l; omega
  | add _ _ h g => omega

inductive Trace (G : Net V) : V × Nat → Nat → V × Nat → Prop
  | nil {a : V × Nat} {w : Int} {b : V × Nat} : G.expand.Link a w b → Trace G a 0 b
  | cons {a : V × Nat} {w : Int} {x : V} {n m : Nat} {b : V × Nat} :
      G.expand.Link a w (x,n+1) → Trace G (x,n) m b → Trace G a (m+1) b

theorem Trace.pre (l : G.expand.Link a w b) (e : Trace G b i c) : Trace G a i c := by
  cases e with
  | nil v => exact .nil (l.add v)
  | cons v t => exact .cons (l.add v) t

theorem Trace.join (h : Trace G a i b) (e : Trace G b j c) : Trace G a (i+j) c := by
  induction h with
  | nil v => rw [Nat.zero_add]; exact Trace.pre v e
  | cons v _ ih => rw [Nat.succ_add]; exact .cons v (ih e)

theorem descend (G : Net V) (x : V) (i : Nat) : Trace G (x,i) i (x,0) := by
  induction i with
  | zero => exact .nil (.same _)
  | succ i ih => exact .cons (.same _) ih

theorem trace (h : Path G.edge G.root x i) : Trace G (G.root,0) i (x,0) := by
  induction h with
  | start => exact .nil (.same _)
  | step _ l ih => exact ih.join (Trace.pre (.edge ⟨rfl,l⟩) (descend _ _ _))

theorem Trace.down (h : Trace G a i b) (u : i ≠ 0) : ∃ k, G.expand.Down a k b := by
  induction h with
  | nil => contradiction
  | @cons a w x n m b l e ih =>
    have t : G.expand.Down a (w+0) (x,n) :=
      .pre l (.left (b := (x,n)) ⟨x,n,rfl,rfl,rfl⟩)
    by_cases z : m = 0
    · subst m
      cases e with
      | nil e => exact ⟨_,t.post e⟩
    obtain ⟨_,p⟩ := ih z
    exact ⟨_,t.add p⟩

theorem Trace.short (s : G.expand.Safe) (h : Trace G a i b) (e : G.expand.Link a w b) :
    i = 0 := by
  apply Classical.byContradiction
  intro u
  obtain ⟨i,p⟩ := h.down u
  have q := p.post e.rev
  have r := down_weight q
  rw [show i + -w = 0 by omega] at q
  exact s a q

theorem length_eq (s : G.expand.Safe) (h : Trace G a i c) (e : Trace G b j c)
    (p : G.expand.Link a w b) : i = j := by
  induction h generalizing b j w with
  | nil v => exact (e.short s (p.rev.add v)).symm
  | @cons a w x n m c l t ih =>
    cases e with
    | nil v => exact (Trace.cons l t).short s (p.add v)
    | @cons _ u y z _ _ q r =>
      have g : G.expand.Link (x,n) _ (y,z) :=
        .left ((l.rev.add p).add q) (b := (x,n)) (d := (y,z))
          ⟨x,n,rfl,rfl,rfl⟩ ⟨y,z,rfl,rfl,rfl⟩
      exact congrArg Nat.succ (ih r g)

theorem safe_iff : G.expand.Safe ↔ ∃ H, Potential G H := by
  refine ⟨fun s => ?_,fun ⟨_,p⟩ => (passes p).1⟩
  let h := fun x => (G.reach x).choose
  have p (x) : Trace G (G.root,0) (h x) (x,0) := trace (G.reach x).choose_spec
  refine ⟨h,length_eq s (p _) (.nil (.same _)) (.same _),?_⟩
  intro x d y e
  exact length_eq s (p y) ((p x).join (Trace.pre (.edge ⟨rfl,e⟩) (descend _ _ _))) (.same _)

end TLCA12.Offset.Pattern.Layered
