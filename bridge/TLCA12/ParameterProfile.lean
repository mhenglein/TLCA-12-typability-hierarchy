import TLCA12.ParameterPowers

/-! A finite family of possible responses, one per parameter, up
to eventual addition of a fixed integer. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine
variable {K V : List Kind} {i j k : Kind}
open Scheme SpanTest
variable {s t : KSub K K}

abbrev Slot (K : List Kind) := (k : Kind) × KVar K k

def readZero : (k : Kind) → Dom k → Nat
  | .star, n => n
  | .arr i j, f => readZero j (f (zero i))

def source : Option (Slot K) → View K
  | none => fun _ => 0
  | some ⟨k,x⟩ => fun ρ => readZero k (ρ x)

def Good (s t : KSub K K) (f : View K) :=
  ∃ (x : Option (Slot K)) (c n : Nat), ∀ p q : Nat, n ≤ p → n ≤ q →
    f (env s t p q (zeros K)) = source x (env s t p q (zeros K)) + c

theorem Good.const (s t : KSub K K) (c : Nat) : Good s t (fun _ => c) :=
  ⟨none,c,0,fun _ _ _ _ => (Nat.zero_add c).symm⟩

theorem Good.succ {f : View K} (h : Good s t f) : Good s t (fun r => f r + 1) := by
  obtain ⟨x,c,n,h⟩ := h
  exact ⟨x,c+1,n,fun p q a b => congrArg Nat.succ (h p q a b)⟩

def classified (s t : KSub K K) : Rule K where
  P f _ := Good s t f
  base := Good.const s t 0
  step h := Good.succ h

/-- The two values agree now, or a known argument determines the
first under every further assignment, up to a fixed offset. -/
def test (s t : KSub K K) (p q : Nat) : Rule K where
  P f g := f (zeros K) = g (zeros K) ∨
    ∃ (a : Ty K) (c : Nat), Good s t (eval a) ∧
      ∀ ρ, f ρ = Nat.add (eval (walk s t a p q) ρ) c
  base := Or.inl rfl
  step := by
    rintro f g (e|⟨a,c,h,u⟩)
    · exact Or.inl (congrArg Nat.succ e)
    · exact Or.inr ⟨a,c+1,h,fun ρ => congrArg Nat.succ (u ρ)⟩

theorem inheritGood (h : Commute s t) {a b : Ty K} {p q c : Nat}
    (g : Good s t (eval b))
    (e : ∀ ρ, eval (walk s t a p q) ρ = Nat.add (eval (walk s t b p q) ρ) c) :
    Good s t (eval a) := by
  obtain ⟨x,z,n,g⟩ := g
  refine ⟨x,z+c,max n (max p q),?_⟩
  intro i j hi hj
  have ext (u : Ty K) :
      eval (walk s t u p q) (env s t (i-p) (j-q) (zeros K)) =
      eval u (env s t i j (zeros K)) := by
    rw [← eval_walk,eval_conv (walk_walk h u p q _ _),Nat.add_sub_of_le (by omega),
      Nat.add_sub_of_le (by omega),eval_walk]
  have w := e (env s t (i-p) (j-q) (zeros K))
  rw [ext,ext,g i j (by omega) (by omega)] at w
  exact w.trans (Nat.add_assoc _ z c)

end TLCA12.Offset.Pattern.Parameter
