import TLCA12.PatternCompare

/-! Collect names only in the two compared expressions. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph
variable {G : Graph V} {M r : Nat} {T : G.Table M} {A B : Shape (G.Token M)}
namespace Table

def names : Shape V → List V
  | .base => []
  | .var v => [v]
  | .arr a b => names a ++ names b

def AtRule (R : Rules V) (f : V → Ty K) (s : Bool → KSub K K) (v : V) :=
  ((f v).sub (s (R.sign v))).Conv
    ((R.rhs v).fold (defaultTy K) Con.arr (fun w => (f w).sub (s (!R.sign v))))

def interpret (p : V → Ty K) := Shape.fold (defaultTy K) Con.arr p

theorem Cross.sound {f : G.Token M → Ty K} {s : Bool → KSub K K} (h : T.Cross A B)
    (l : ∀ p ∈ names A, AtRule T.rules f s p)
    (r : ∀ p ∈ names B, AtRule T.rules f s p) :
    ((interpret f A).sub (s true)).Conv ((interpret f B).sub (s false)) := by
  induction h with
  | @pos p e =>
    have a := l p List.mem_cons_self
    have eq : T.rules.sign p = true := e
    unfold interpret
    conv => rhs; rw [foldSub]
    unfold AtRule at a
    rw [eq] at a
    exact a
  | @neg p e =>
    have a := r p List.mem_cons_self
    have eq : T.rules.sign p = false := e
    unfold interpret
    rw [foldSub]
    unfold AtRule at a
    rw [eq] at a
    exact a.symm
  | base => exact .refl _
  | arr _ _ i j =>
    exact .arr (i (fun p e => l p (List.mem_append_left _ e))
      (fun p e => r p (List.mem_append_left _ e)))
      (j (fun p e => l p (List.mem_append_right _ e))
      (fun p e => r p (List.mem_append_right _ e)))

def needed (T : G.Table M) (xs : List V) :=
  xs.flatMap fun v => names (T.val v 1) ++ names (T.val v 0)

end Table

end Graph
end TLCA12.Offset.Pattern
