import TLCA12.PatternBeta

/-! Interpret an expression with one list of argument slots per head. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

def draw (xs : List V) (g : V → Con K (arity xs .star)) (p : V → Ty K) : Expr V → Ty K
  | .arg v => p v
  | .ground => defaultTy K
  | .arr a b => .arr (draw xs g p a) (draw xs g p b)
  | .call v f => apps (i := .star) (fun x => draw xs g p (f x)) xs (g v)

variable {g : V → Con K (arity xs .star)} {p : V → Ty K}

theorem draw.ok (fg : ∀ v, (g v).Fits 1) (fp : ∀ v, (p v).Fits 1)
    (a : Expr V) : (draw xs g p a).Fits 1 := by
  induction a with
  | arg v => exact fp v
  | ground => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | arr a b i j => exact ⟨i,j⟩
  | call v f ih => exact apps.ok (Nat.zero_le _) ih _ (fg v)

theorem draw.sub (u : KSub K W) (a : Expr V) :
    (draw xs g p a).sub u =
      draw xs (fun v => (g v).sub u) (fun v => (p v).sub u) a := by
  induction a with
  | arg v | ground => rfl
  | arr a b i j => rw [draw,Con.sub,i,j,draw]
  | call v f ih => rw [draw,apps.sub,draw,funext ih]

theorem draw.fill (a : Expr V) (q : V → Expr V) :
    draw xs g p (Expr.fill q a) =
      draw xs g (fun v => draw xs g p (q v)) a := by
  induction a with
  | arg v | ground => rfl
  | arr a b i j => rw [Expr.fill,draw,i,j,draw]
  | call v f ih => rw [Expr.fill,draw,draw,funext ih]

end TLCA12.Offset.Pattern
