import TLCA12.PairShapeChain
import TLCA12.MinBoundCut

/-! The same two-node term detects failure of the receiving prefix
condition for every pair. All smaller solvable terms in one slot
already admit ordinary sharing at order zero. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

open Adapter Return Mismatch

variable {X : Type} {a b : List X} {D : Alphabet X} {r : Nat}

def delay : Tm := .lam (.var 1)

theorem size : delay.Normal ∧ delay.nodes = 2 := ⟨trivial,rfl⟩

private abbrev K := [Kind.star]

private def step : KSub K K
  | _, .top => .arr (.var .top) (.var .top)
  | _, .old x => nomatch x

theorem delay_one (a b : List X) (r : Nat) :
    One (loop a b) (fun _ => some delay) r := by
  let X₀ : Con K .star := .var .top
  have hx : X₀.Fits r := Nat.zero_le _
  refine ⟨K,step,fun _ => .arr X₀ X₀,fun _ => X₀,?_,fun ⦃_⦄ _ h => h,?_,
    fun _ => ⟨hx,hx⟩,fun _ => hx,?_,?_⟩
  · intro j hj
    obtain rfl : j = .star := by simpa [K] using hj
    exact Nat.zero_le _
  · intro i x _
    cases x with
    | top => exact ⟨hx,hx⟩
    | old y => cases y
  · rintro _ t e
    cases e
    exact .lam (.var rfl hx) hx
  · intro e
    exact .var rfl ⟨hx,hx⟩

theorem no_delay (a b : List X) (r : Nat) :
    ¬ AtOrder r (loop a b).d (fun _ => some delay) := by
  rintro ⟨W,A,g⟩
  exact MinBound.no_K r ⟨W,A (),.lam ((g ()).2 _ rfl) (g ()).1⟩

theorem delay_iff [DecidableEq X] (D : Alphabet X) (a b : List X) (r : Nat) :
    Sol D r a b delay ↔ ¬ Divides D b a := by
  have s : Uniform (loop a b) a b := ⟨fun _ => rfl,fun _ => rfl⟩
  exact ⟨fun h d => no_delay a b r ((ordinary_iff s d).mp h),
    fun h => fromOne s h (delay_one a b r)⟩

private theorem used {V : List Kind} {Γ : OCtx V} {T : Con V .star} {i : Nat}
    (h : Ranked r Γ (.var i) T) : i < Γ.length := by
  generalize eq : Tm.var i = t at h
  induction h with
  | var get _ =>
    cases eq
    exact (List.getElem?_eq_some_iff.mp get).choose
  | ap | lam => cases eq
  | gen _ _ ih => simpa [OCtx.wk] using ih eq
  | inst _ _ _ ih | conv _ _ _ ih => exact ih eq

theorem smaller {m : Tm} (small : m.nodes < 2) (sol : Sol D r a b m) :
    AtOrder 0 (loop a b).d (fun _ => some m) := by
  have pos := MinBoundCut.nodes_pos m
  obtain ⟨i,rfl⟩ := MinBoundCut.nodes_one (show m.nodes = 1 by omega)
  obtain ⟨W,S,A,B,_,body,_⟩ := sol_iff.mp sol
  have lt : i < 1 := used body
  have eq : i = 0 := by omega
  subst i
  refine ⟨[],fun _ => MinBound.bottom [],fun _ => ⟨MinBound.bottom_fits _,?_⟩⟩
  intro t e
  cases e
  exact .var rfl (MinBound.bottom_fits _)

end TLCA12.Offset.PairShape
