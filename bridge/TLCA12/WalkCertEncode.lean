import TLCA12.WalkCertReduction
import TLCA12.WalkCertOne

/-! Any graph, including an infinite one, can be tested using at most
three visible arrows per variable judgement. Use the common-target
idea in issue #304, with an extra codomain to expose both roots.
The pad belongs to the vertex, so it introduces no global fan-in. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest
variable {V : Type} {G : Graph V} {r : Nat}

inductive Name (V : Type) where
  | src (x : V)
  | dst (x : V)
  | pad (x : V)

inductive Demand (G : Graph V) : V → Form (Name V) → Form (Name V) → Prop
  | ask {x y} : G.ask x y → Demand G x (.hole (.src x)) (.hole (.src y))
  | store (x) : Demand G x (.hole (.src x)) (.hole (.dst x))
  | split {x a b} : G.fork x a b →
      Demand G x (.arr (.hole (.src a)) (.hole (.src b))) (.hole (.dst x))

def wrap (x : V) (a : Form (Name V)) := Form.arr a (.hole (.pad x))

theorem size {x : V} {a b} (h : Demand G x a b) :
    Pairs.count (wrap x a) + Pairs.count (wrap x b) ≤ 3 := by
  cases h <;> simp [wrap,Pairs.count]

/-- With both roots exposed, two visible arrows always work, even
simultaneously. The filling, substitutions and context are fixed here. -/
theorem two_exposed {a b c d : Form V}
    (h : Pairs.count (.arr a b) + Pairs.count (.arr c d) ≤ 2) :
    let f := fun _ : V => defaultTy []
    Ranked 0 [(((Form.arr a b).read f).sub KSub.identity)] (.var 0)
      (((Form.arr c d).read f).sub KSub.identity) := by
  rw [Pairs.count,Pairs.count] at h
  obtain ⟨_,rfl⟩ := Pairs.Small.leaf (a := a) (by omega)
  obtain ⟨_,rfl⟩ := Pairs.Small.leaf (a := b) (by omega)
  obtain ⟨_,rfl⟩ := Pairs.Small.leaf (a := c) (by omega)
  obtain ⟨_,rfl⟩ := Pairs.Small.leaf (a := d) (by omega)
  have e : (defaultTy []).Fits 0 := ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact .var rfl ⟨e,e⟩

def Tiny (G : Graph V) (r : Nat) :=
  ∃ (K : List Kind) (f : Name V → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ n, (f n).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ ∀ ⦃x a b⦄, Demand G x a b →
      Ranked r [((wrap x a).read f).sub s] (.var 0) (((wrap x b).read f).sub t)

theorem tiny_iff : Tiny G r ↔ G.Solution r := by
  constructor
  · rintro ⟨K,f,s,t,k,p,u,v,c,g⟩
    have actual ⦃x a b⦄ (h : Demand G x a b) :
        ((a.read f).sub s).Conv ((b.read f).sub t) := (SpanTest.arrows (g h)).1
    refine ⟨K,fun x => (f (.src x)).sub s,s,t,k,fun _ => (p _).sub u,u,v,c,?_,?_⟩
    · intro x a b e
      exact (actual (.store x)).trans (actual (.split e)).symm
    · intro x y e
      exact ((actual (.ask e)).sub s).trans (c (f (.src y))).symm
  · rintro ⟨K,A,s,t,k,p,u,v,c,h,g⟩
    let f : Name V → Ty K
      | .src x => (A x).sub t
      | .dst x => (A x).sub s
      | .pad _ => defaultTy K
    have fits (x) : (f x).Fits r := by
      cases x with
      | src x => exact (p x).sub v
      | dst x => exact (p x).sub u
      | pad x => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    refine ⟨K,f,s,t,k,fits,u,v,c,?_⟩
    intro x a b d
    have eq : ((a.read f).sub s).Conv ((b.read f).sub t) := by
      cases d with
      | @ask y e => exact (c (A x)).symm.trans ((g e).sub t)
      | store => exact (c (A x)).symm
      | @split a b e => exact (((h e).sub t).sub s).symm.trans (c (A x)).symm
    exact (Ranked.var rfl ((Form.read.ok fits (wrap x a)).sub u)).conv
      (.arr eq (.refl _)) ((Form.read.ok fits (wrap x b)).sub v)

theorem tiny_reduction (R : Nat → Nat → Bool) (r : Nat) :
    Tiny (graph (blocks R)) r ↔ ∃ k, ∀ j, R k j = true :=
  tiny_iff.trans (reduction R r)

theorem tiny_criterion (D : Nat → Nat) :
    (∃ r, Tiny (graph D) r) ↔ ∃ r, Growth D r :=
  (exists_congr fun _ => tiny_iff).trans criterion

theorem tiny_least_two : Tiny (graph (level 0)) 2 ∧ ¬ Tiny (graph (level 0)) 1 :=
  ⟨tiny_iff.mpr (ceiling 0),fun h => least_two.2 (judgement.mpr (graph_iff.mp (tiny_iff.mp h)))⟩

theorem tiny_none (r : Nat) : ¬Tiny (graph diagonal) r :=
  fun h => no_diagonal r (tiny_iff.mp h)

theorem tiny_finite (D : Nat → Nat) (N : Nat) : Tiny (before D N) 0 :=
  tiny_iff.mpr (finite_requests D N)

end TLCA12.Offset.Pattern.WalkRay
