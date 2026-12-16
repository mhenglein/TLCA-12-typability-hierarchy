import TLCA12.ParameterStrict

/-! A map is a uniform constructor context, with one hole.
It need not bind a variable at its input kind. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

structure Op (r : Nat) (i j : Kind) where
  run : {V : List Kind} → Con V i → Con V j
  ok : ∀ {V} {a : Con V i}, a.Fits r → (run a).Fits r
  sub : ∀ {V W} (a : Con V i) (s : KSub V W), (run a).sub s = run (a.sub s)

namespace Op

theorem ext (p : Op r i j) {a b : Con V i} (h : Ext a b) :
    Ext (p.run a) (p.run b) := by
  have z := only_ext (p.run (.var (.top (V := [])))) h
  rw [p.sub,p.sub] at z
  exact z

theorem ren (p : Op r i j) (a : Con V i) (u : KRen V W) :
    (p.run a).ren u = p.run (a.ren u) := by
  simp only [Con.ren_eq_sub,p.sub]

def id (r : Nat) (i : Kind) : Op r i i where
  run a := a
  ok h := h
  sub _ _ := rfl

def seq (p : Op r i j) (q : Op r j k) : Op r i k where
  run a := q.run (p.run a)
  ok h := q.ok (p.ok h)
  sub _ _ := by rw [q.sub,p.sub]

variable {I J : Kind}

def lift (a : Op r I i) (b : Op r j J) (h : (Kind.arr I J).order ≤ r) :
    Op r (.arr i j) (.arr I J) where
  run f := .lam (b.run ((f.ren KRen.wk).ap (a.run (.var .top))))
  ok u := ⟨h,b.ok ⟨u.ren _,a.ok (Nat.le_of_succ_le (Nat.max_le.mp h).1)⟩⟩
  sub f s := by simp only [Con.sub,b.sub,a.sub,Con.sub_wk,KSub.lift]

theorem call (a : Op r I i) (b : Op r j J) (h : (Kind.arr I J).order ≤ r)
    (f : Con V (.arr i j)) (x : Con V I) :
    Ext (((a.lift b h).run f).ap x) (b.run (f.ap (a.run x))) := by
  apply Ext.trans (Ext.beta _ _)
  unfold Con.openAt
  simp only [b.sub,a.sub,Con.sub,Selector.cancel,KSub.first]
  exact .refl _

end Op

structure Retract (r : Nat) (i j : Kind) where
  up : Op r i j
  down : Op r j i
  law : ∀ {V} (x : Con V i), Ext (down.run (up.run x)) x

namespace Retract

def id (r : Nat) (i : Kind) : Retract r i i :=
  ⟨Op.id r i,Op.id r i,fun _ => .refl _⟩

def seq (p : Retract r i j) (q : Retract r j k) : Retract r i k :=
  ⟨p.up.seq q.up,q.down.seq p.down,fun _ => (p.down.ext (q.law _)).trans (p.law _)⟩

def arrow {I J : Kind} (p : Retract r i I) (q : Retract r j J)
    (h : (Kind.arr i j).order ≤ r) (u : (Kind.arr I J).order ≤ r) :
    Retract r (.arr i j) (.arr I J) where
  up := p.down.lift q.up u
  down := p.up.lift q.down h
  law f := by
    apply Ext.abs
    rw [Op.ren,Op.ren]
    apply Ext.trans (Op.call _ _ _ _ _)
    apply Ext.trans (q.down.ext (Op.call _ _ _ _ _))
    exact (q.law _).trans (.ap (.refl _) (p.law _))

end Retract

end TLCA12.Offset.Pattern.Parameter.Arity
