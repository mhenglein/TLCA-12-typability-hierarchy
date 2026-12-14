import TLCA12.PatternShape

/-! Each marked vertex is an arrow with two children. Each request
asks for equality after acting at the two ends. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}

structure Graph (V : Type) where
  fork : V → V → V → Prop
  ask : V → V → Prop

namespace Graph

/-- Shifted links. The only decomposition rule is arrow injectivity. -/
inductive Link (G : Graph V) : V → Int → V → Prop
  | same (v) : Link G v 0 v
  | edge {v w} : G.ask v w → Link G v 1 w
  | rev {x i y} : Link G x i y → Link G y (-i) x
  | add {x i y j z} : Link G x i y → Link G y j z → Link G x (i+j) z
  | left {x i y a b c d} : Link G x i y → G.fork x a b → G.fork y c d → Link G a i c
  | right {x i y a b c d} : Link G x i y → G.fork x a b → G.fork y c d → Link G b i d

/-- A strict path descends through at least one arrow. -/
inductive Down (G : Graph V) : V → Int → V → Prop
  | left {x a b} : G.fork x a b → Down G x 0 a
  | right {x a b} : G.fork x a b → Down G x 0 b
  | pre {x i y j z} : Link G x i y → Down G y j z → Down G x (i+j) z
  | post {x i y j z} : Down G x i y → Link G y j z → Down G x (i+j) z
  | add {x i y j z} : Down G x i y → Down G y j z → Down G x (i+j) z

variable {G : Graph V} {x y z a b c d : V} {i j k : Int}

def Safe (G : Graph V) := ∀ v, ¬ G.Down v 0 v

def Aligned (G : Graph V) :=
  ∀ ⦃x y i j k⦄, G.Down x i x → G.Down x j y → G.Down y k y →
    (0 < i ↔ 0 < k)

theorem Down.times (a : G.Down x i x) (n : Nat) (h : 0 < n) :
    G.Down x (i*n) x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; simpa using a
    simpa [Int.mul_add] using (ih (by omega)).add a

theorem Link.times (a : G.Link x i x) (n : Nat) :
    G.Link x (i*n) x := by
  induction n with
  | zero => simpa using Link.same (G := G) x
  | succ n ih => simpa [Int.mul_add] using ih.add a

end Graph
end TLCA12.Offset.Pattern
