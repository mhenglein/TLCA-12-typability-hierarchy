import TLCA12.WalkCertSquare
import TLCA12.WalkCertWindow

/-! The additional obstruction on a ray is exactly non-elementary
cumulative growth, when the order is existential. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest Spine Positive
variable {D : Nat → Nat} {r : Nat}

abbrev op (r : Nat) := Kind.arr (κ (r+1)) .star
abbrev ctx (r : Nat) := [op r]

theorem op_order (r : Nat) : (op r).order = r+2 := by
  simp [Kind.order]

def call (r : Nat) (f : Con (ctx r) (κ (r+1))) : Ty (ctx r) := .ap (.var .top) f

def body (r b : Nat) : Ty (κ (r+1) :: ctx r) :=
  let next := boost r b (Con.var .top)
  feed r next (.ap (.var (.old .top)) next)

def action (r b : Nat) : KSub (ctx r) (ctx r)
  | _, .top => .lam (body r b)
  | _, .old z => nomatch z

theorem act_fits (r b : Nat) : KSub.Fits (r+2) (action r b) := by
  intro i x _
  cases x with
  | old z => cases z
  | top =>
    have h : (op r).order ≤ r+2 := Nat.le_of_eq (op_order _)
    have a : r+1 ≤ r+2 := by omega
    have arg := boost_fits a (f := Con.var (KVar.top (V := ctx r) (k := κ (r+1))))
      (by change (κ (r+1)).order ≤ _; rwa [κ_order]) b
    exact ⟨h,feed_fits a arg ⟨h,arg⟩⟩

theorem unfold_call (r b m : Nat) :
    ((call r (boost r m (seed r))).sub (action r b)).Conv
      (pile (tower (r+1) (m+b)) (call r (boost r (m+b) (seed r)))) := by
  let f := boost r m (seed r (K := ctx r))
  have u : f.sub (action r b) = f := by unfold f; rw [boost_sub,seed_sub]
  change (Con.ap (.lam (body r b)) (f.sub (action r b))).Conv _
  rw [u]
  apply (Con.Conv.beta (body r b) f).trans
  have eq : (body r b).openAt f = feed r (boost r b f) (call r (boost r b f)) := by
    unfold Con.openAt body
    simp only [feed_sub,boost_sub,Con.sub,KSub.first]
    rfl
  rw [eq,boost_add]
  have a := generates r (m+b) (call r (boost r b f))
  rw [boost_add] at a
  exact a

theorem nonlinear (h : Growth D (r+1)) : Realizes D (r+2) := by
  obtain ⟨a,b,g⟩ := h
  let supply := fun n => tower (r+1) (a+b*(n+1))
  have enough (n : Nat) : D n ≤ supply n :=
    Nat.le_trans (Nat.le_add_left _ (total D n)) (g (n+1))
  have k : Bounded (r+2) (ctx r) := by simp [Bounded,ctx,op_order]
  apply reserve k (act_fits r b)
    (A := fun n => call r (boost r (a+b*n) (seed r))) _ supply
    (balance D supply) (balance_step supply enough)
  · intro n
    dsimp only [supply]
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact unfold_call r b _
  · intro n
    exact ⟨Nat.le_of_eq (op_order r),boost_fits (by omega) (seed_fits (by omega)) _⟩

theorem criterion :
    (∃ r, (graph D).Solution r) ↔ ∃ r, Growth D r := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,(graph_iff.mp h).growth⟩
  · rintro ⟨_|r,h⟩
    · exact ⟨0,zero_iff.mpr h⟩
    · exact ⟨r+2,graph_iff.mpr (nonlinear h)⟩

theorem judgement_criterion :
    (∃ r, Judgements D r) ↔ ∃ r, Growth D r := by
  rw [← criterion]
  exact exists_congr fun _ => judgement.trans graph_iff.symm

end TLCA12.Offset.Pattern.WalkRay
