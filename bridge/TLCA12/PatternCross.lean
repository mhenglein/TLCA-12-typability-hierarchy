import TLCA12.PatternShift

/-! Each comparison at adjacent positions needs only a finite tree of
rule instances. The later expression is on the supplier side. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}
variable {p q : G.Token M}

namespace Table

inductive Cross (T : G.Table M) : Shape (G.Token M) → Shape (G.Token M) → Prop
  | pos {p : G.Token M} : p.sign = true → Cross T (.var p) (T.rules.rhs p)
  | neg {p : G.Token M} : p.sign = false → Cross T (T.rules.rhs p) (.var p)
  | base : Cross T .base .base
  | arr {l r a b : Shape (G.Token M)} :
      Cross T l a → Cross T r b → Cross T (.arr l r) (.arr a b)

variable (T : G.Table M)

theorem later (h : ∃ p, G.Cut M x (t+1) p) (e : h.choose.sign = true) :
    T.Cross (T.val x (t+1)) (T.val x t) := by
  have a : T.val x (t+1) = .var h.choose := (T.eval _ _).unique (.cut h)
  have b : T.val x t = T.rules.rhs h.choose := by
    apply T.equal
    simp only [Token.prev,e,↓reduceIte]
    rw [show h.choose.time-1-t = h.choose.time-(t+1) by omega]
    exact h.choose_spec
  rw [a,b]
  exact .pos e

theorem earlier (h : ∃ p, G.Cut M x t p) (e : h.choose.sign = false) :
    T.Cross (T.val x (t+1)) (T.val x t) := by
  have a : T.val x t = .var h.choose := (T.eval _ _).unique (.cut h)
  have b : T.val x (t+1) = T.rules.rhs h.choose := by
    apply T.equal
    simp only [Token.prev,e,↓reduceIte,Bool.false_eq_true]
    rw [show h.choose.time+1-(t+1) = h.choose.time-t by omega]
    exact h.choose_spec
  rw [b,a]
  exact .neg e

theorem boundary (s : G.Safe) (x : V) (t : Int) :
    T.Cross (T.val x (t+1)) (T.val x t) ∨ (G.Free M x (t+1) ∧ G.Free M x t) := by
  by_cases h : ∃ p, G.Cut M x (t+1) p
  · left
    cases e : h.choose.sign with
    | true => exact T.later h e
    | false =>
      have a := Cut.earlier h.choose_spec e
      exact T.earlier a ((Cut.sameSign s a.choose_spec h.choose_spec).trans e)
  by_cases a : ∃ p, G.Cut M x t p
  · left
    cases e : a.choose.sign with
    | false => exact T.earlier a e
    | true => exact (h (Cut.later a.choose_spec e)).elim
  exact Or.inr ⟨h,a⟩

end Table

end Graph
end TLCA12.Offset.Pattern
