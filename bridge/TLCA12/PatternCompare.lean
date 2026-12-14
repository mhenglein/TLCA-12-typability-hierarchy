import TLCA12.PatternCross

/-! Compare at consecutive times by induction on the later evaluation. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}

namespace Table
variable (T : G.Table M)

theorem compare (s : G.Safe) (x : V) (t : Int) :
    T.Cross (T.val x (t+1)) (T.val x t) := by
  suffices ∀ y u C, G.Eval M y u C → T.Cross (T.val y u) (T.val y (u-1)) by
    simpa using this x (t+1) _ (T.eval x (t+1))
  intro y u C h
  induction h with
  | @cut x t e =>
    have a := T.boundary s x (t-1)
    rw [show t-1+1 = t by omega] at a
    exact a.resolve_right fun f => f.1 e
  | @base x t f g =>
    have a := T.boundary s x (t-1)
    rw [show t-1+1 = t by omega] at a
    rcases a with h|⟨_,d⟩
    · exact h
    have e : ∀ l r i, ¬G.ForkAt x (t-1) l r i := by
      intro l r i b
      have v := b.raise
      rw [show t-1+1 = t by omega] at v
      exact g _ _ _ v
    rw [(T.eval _ _).unique (.base f g),(T.eval _ _).unique (.base d e)]
    exact .base
  | @arr x l r t u _ _ f g _ _ i j =>
    have a := T.boundary s x (t-1)
    rw [show t-1+1 = t by omega] at a
    rcases a with h|⟨_,d⟩
    · exact h
    have b : G.ForkAt x (t-1) l r (u-1) := by
      apply ForkAt.shift
      rwa [show t-1+1 = t by omega]
    rw [T.arrow f g,T.arrow d b]
    exact .arr i j

end Table

end Graph
end TLCA12.Offset.Pattern
