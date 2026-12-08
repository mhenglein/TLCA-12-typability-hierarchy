import FrontierResearch.Problem5.F1.Q010

/-! The numerical order bound, substitution and explicit controls for the numeral typing. -/

namespace FrontierResearch.Problem5.F1.Boundary

open Omega

/-- The order convention in the TLCA statement gives proper types order zero. -/
def kindOrder : Kind → Nat
  | .star => 0
  | .arr dom cod => max (kindOrder dom + 1) (kindOrder cod)

private theorem kindOrder_zero_iff (k : Kind) : kindOrder k = 0 ↔ k = .star := by
  cases k with
  | star => simp [kindOrder]
  | arr dom cod =>
    have h := Nat.le_max_left (kindOrder dom + 1) (kindOrder cod)
    simp only [kindOrder, reduceCtorEq, iff_false]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h)

/-- The syntactic grammar used by the rules is exactly the numeric order bound. -/
theorem firstKind_iff_order_le_one (k : Kind) : FirstKind k ↔ kindOrder k ≤ 1 := by
  induction k with
  | star => exact ⟨fun _ => by decide, fun _ => inferInstance⟩
  | arr dom cod _ ih =>
    constructor
    · intro hk
      cases dom with
      | star =>
        have ck : FirstKind cod := ⟨hk.ok⟩
        exact Nat.max_le.mpr ⟨by decide, ih.mp ck⟩
      | arr u v => cases hk.ok
    · intro h
      have bounds := Nat.max_le.mp h
      have hd := bounds.1
      have zero : kindOrder dom = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ hd)
      obtain rfl := (kindOrder_zero_iff dom).mp zero
      have ck := ih.mpr bounds.2
      exact ⟨ck.ok⟩


private theorem lift_rename {d e : List Kind} {r : Nat → Nat} {q : Kind}
    (hr : ∀ {i k}, d[i]? = some k → e[r i]? = some k) :
    ∀ {i k}, (q :: d)[i]? = some k → (q :: e)[upRen r i]? = some k := by
  intro i k h
  cases i with
  | zero => exact h
  | succ i => exact hr h

private theorem kind_rename {d e : List Kind} {r : Nat → Nat}
    (h : HasKind d t k) (hr : ∀ {i j}, d[i]? = some j → e[r i]? = some j) :
    HasKind e (t.rename r) k := by
  induction h generalizing e r with
  | var hv => exact .var (hr hv)
  | arr _ _ ia ib => exact .arr (ia hr) (ib hr)
  | all _ ib => exact .all (ib (lift_rename hr))
  | abs _ ib => exact .abs (ib (lift_rename hr))
  | app _ _ iF iA => exact .app (iF hr) (iA hr)

private theorem lift_subst {d e : List Kind} {s : Nat → Ty} {q : Kind}
    (hs : ∀ {i k}, d[i]? = some k → FirstKind k → HasKind e (s i) k) :
    ∀ {i k}, (q :: d)[i]? = some k → FirstKind k → HasKind (q :: e) (liftSub s i) k := by
  intro i k h hk
  cases i with
  | zero => exact .var h
  | succ i =>
    exact kind_rename (hs h hk) (fun {_ _} hx => hx)

/-- Simultaneous substitution of first-order constructors preserves kinding. -/
theorem kind_subst {d e : List Kind} {s : Nat → Ty} (h : HasKind d t k)
    (hs : ∀ {i j}, d[i]? = some j → FirstKind j → HasKind e (s i) j) :
    HasKind e (t.subst s) k := by
  induction h generalizing e s with
  | var hv => exact hs hv inferInstance
  | arr _ _ ia ib => exact .arr (ia hs) (ib hs)
  | all _ ib => exact .all (ib (lift_subst hs))
  | abs _ ib => exact .abs (ib (lift_subst hs))
  | app _ _ iF iA => exact .app (iF hs) (iA hs)

/-- The kinding premise on the result of beta contraction follows from its inputs. -/
theorem kind_instantiate (hb : HasKind (q :: d) b j) (ha : HasKind d a q) :
    HasKind d (instantiate b a) j := by
  apply kind_subst hb
  intro i k hi hk
  cases i with
  | zero =>
    have : q = k := Option.some.inj hi
    exact this ▸ ha
  | succ i => exact .var hi

/-- Every assigned result is a proper type in the same constructor context. -/
theorem typing_is_proper (h : HasType d g t a) : HasKind d a .star := by
  induction h with
  | var _ hk => exact hk
  | lam ha _ ih => exact .arr ha ih
  | app _ _ ih _ => cases ih with | arr _ hb => exact hb
  | gen _ ih => exact .all ih
  | inst _ ha ih => cases ih with | all hb => exact kind_instantiate hb ha
  | conv _ _ hb _ => exact hb

/-- A closed judgment is a witness for the existential Curry-typability statement. -/
theorem numeral_family_typable (m n : Nat) :
    F1.Typable (.app (.app (Q010.numeral m) (Q010.numeral n)) Term.kestrel) := by
  exact ⟨[], [], _, trivial, (fun _ h => nomatch h), Q010.numeralPairKTyping m n⟩

-- These types state the expected answer without any exponent left to compute.
example (n : Nat) :
    HasType [] [] (.app (.app (Q010.numeral 0) (Q010.numeral n)) Term.kestrel)
      (.all .star (.arr (.var 0) (.arr Q010.domain (.var 0)))) :=
  Q010.numeralPairKTyping 0 n

example (m : Nat) :
    HasType [] [] (.app (.app (Q010.numeral (m+1)) (Q010.numeral 0)) Term.kestrel)
      (.all .star (.arr (.var 0) (.var 0))) := by
  simpa [Q010.arrows] using Q010.numeralPairKTyping (m+1) 0

end FrontierResearch.Problem5.F1.Boundary
