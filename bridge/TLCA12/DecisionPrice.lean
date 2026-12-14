import TLCA12.DecisionPivot

/-! Exact signed lower bounds. In contrast to intervals, an
unbounded price guarantees a witness at every requested budget. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

inductive Price where
  | empty
  | fixed : Int → Price
  | unbounded
  deriving DecidableEq, Repr

namespace Price

def allows : Price → Int → Prop
  | .empty, _ => False
  | .fixed i, b => i ≤ b
  | .unbounded, _ => True

def either : Price → Price → Price
  | .empty, a | a, .empty => a
  | .fixed i, .fixed j => .fixed (min i j)
  | _, _ => .unbounded

def plus : Price → Price → Price
  | .empty, _ | _, .empty => .empty
  | .fixed i, .fixed j => .fixed (i+j)
  | _, _ => .unbounded

def loop : Price → Price
  | .empty => .fixed 0
  | .fixed i => if i < 0 then .unbounded else .fixed 0
  | .unbounded => .unbounded

theorem either_iff (p q : Price) (b : Int) :
    (either p q).allows b ↔ p.allows b ∨ q.allows b := by
  cases p <;> cases q <;> simp [either,allows] <;> omega

theorem plus_iff (p q : Price) (b : Int) :
    (plus p q).allows b ↔ ∃ u v : Int, p.allows u ∧ q.allows v ∧ u+v ≤ b := by
  cases p <;> cases q <;> simp only [plus,allows] <;>
    try exact ⟨False.elim, by rintro ⟨_,_,_,_,_⟩; contradiction⟩
  · rename_i i j
    constructor
    · exact fun h => ⟨i,j,by omega⟩
    · rintro ⟨a,c,_,_,_⟩; omega
  · rename_i i
    exact ⟨fun _ => ⟨i,b-i,by omega,trivial,by omega⟩,fun _ => trivial⟩
  · rename_i j
    exact ⟨fun _ => ⟨b-j,j,trivial,by omega,by omega⟩,fun _ => trivial⟩
  · exact ⟨fun _ => ⟨b,0,trivial,trivial,by omega⟩,fun _ => trivial⟩

theorem loop_iff (p : Price) (b : Int) :
    p.loop.allows b ↔ p.allows (-1) ∨ 0 ≤ b := by
  cases p with
  | empty | unbounded => simp [loop,allows]
  | fixed i =>
    by_cases e : i < 0
    · simp [loop,allows,e];omega
    · simp [loop,allows,e];omega

end Price

def weight (b : Bool) (k : Int) := if b then k else -k

theorem weight.add (b : Bool) (i j : Int) : weight b (i+j) = weight b i + weight b j := by
  unfold weight; split <;> omega

theorem weight.zero (b : Bool) : weight b 0 = 0 := by simp [weight]

def Best (b : Bool) (P : Language) (p : Price) :=
  ∀ a : Int, p.allows a ↔ ∃ i, P i ∧ weight b i ≤ a

def Times (P Q : Language) : Language := fun k => ∃ i j, P i ∧ Q j ∧ k = i+j

namespace Best
variable {b : Bool} {P Q : Language} {p q : Price}

theorem congr (h : Best b P p) (e : ∀ k, P k ↔ Q k) : Best b Q p := by
  intro a
  simp only [h a,e]

theorem either (h : Best b P p) (g : Best b Q q) :
    Best b (fun k => P k ∨ Q k) (p.either q) := by
  intro a
  rw [Price.either_iff,h,g]
  constructor
  · rintro (⟨i,t,w⟩|⟨i,t,w⟩)
    · exact ⟨i,Or.inl t,w⟩
    · exact ⟨i,Or.inr t,w⟩
  · rintro ⟨i,t|t,w⟩
    · exact .inl ⟨i,t,w⟩
    · exact .inr ⟨i,t,w⟩

theorem plus (h : Best b P p) (g : Best b Q q) :
    Best b (Times P Q) (p.plus q) := by
  intro a
  rw [Price.plus_iff]
  constructor
  · rintro ⟨u,v,hp,hq,z⟩
    obtain ⟨i,f,x⟩ := (h _).mp hp
    obtain ⟨j,t,y⟩ := (g _).mp hq
    exact ⟨i+j,⟨i,j,f,t,rfl⟩,by rw [weight.add];omega⟩
  · rintro ⟨_,⟨i,j,f,t,rfl⟩,w⟩
    exact ⟨_,_,(h _).mpr ⟨i,f,Int.le_refl _⟩,(g _).mpr ⟨j,t,Int.le_refl _⟩,
      by rwa [← weight.add]⟩

end Best
end TLCA12.Offset.Pattern.Decision
