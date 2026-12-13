import TLCA12.PaletteAmbient

/-! Quantify a parameter list while keeping the selector context free.
The two injections distinguish the bound variables from the free ones. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme

variable {L K W : List Kind} {j : Kind} {m : Tm} {r : Nat}

def localRen (L K : List Kind) := (Padding.left 1 K L).up
def outerRen (L K : List Kind) := (Padding.right 1 K L).up

def under (s : KSub K K) : (L : List Kind) → KSub (L ++ K) (L ++ K)
  | [] => s
  | i :: xs => (under s xs).lift i

theorem localFixed (s : KSub K K) (x : KVar L j) :
    under s L (localRen L K x) = .var (localRen L K x) := by
  induction L generalizing j with
  | nil => cases x
  | cons i L ih =>
    cases x with
    | top => rfl
    | old x =>
      change (under s L (localRen L K x)).ren KRen.wk = _
      rw [ih]
      rfl

theorem localSub (s : KSub K K) (a : Con L j) :
    (a.ren (localRen L K)).sub (under s L) = a.ren (localRen L K) := by
  rw [Con.ren_sub,Con.ren_eq_sub]
  congr 1
  funext i x
  exact localFixed s x

theorem outerSub (s : KSub K K) (a : Con K j) (L : List Kind) :
    (a.ren (outerRen L K)).sub (under s L) = (a.sub s).ren (outerRen L K) := by
  rw [Con.ren_sub,Con.sub_ren]
  congr 1
  funext i x
  induction L with
  | nil =>
    have e : (outerRen [] K).toSub = KSub.identity := by funext _ x; rfl
    rw [Con.ren_eq_sub,e,Con.sub_id]
    rfl
  | cons y ys ih =>
    change (under s ys (outerRen ys K x)).ren KRen.wk = _
    rw [ih,Con.ren_ren]
    rfl

def bind (K : List Kind) : (L : List Kind) → Con (L ++ K) .star → Con K .star
  | [], A => A
  | j :: L, A => bind K L (.all j A)

theorem bindFits {P : Con (L ++ K) .star} (ok : Bounded r L) (h : P.Fits r) :
    (bind K L P).Fits r := by
  induction L with
  | nil => exact h
  | cons j L ih =>
    exact ih (P := .all j P) (fun k hk => ok k (List.mem_cons_of_mem _ hk))
      ⟨ok _ List.mem_cons_self,h⟩

/-- The declaration and result must be generalized together. -/
theorem generalizeOne {P Q : Con (j::K) .star} (fit : P.Fits r)
    (h : Ranked r [P] m Q) (hj : j.order ≤ r) :
    Ranked r [.all j P] m (.all j Q) := by
  apply Ranked.gen _ hj
  refine changeInput ?_ h
  have step := Ranked.inst (.var .top)
    (Ranked.var (Γ := [(.all j P : Con K .star).ren (KRen.wk (j := j))])
      (i := 0) rfl (Con.Fits.ren (a := Con.all j P) ⟨hj,fit⟩ _)) hj
  have eq : (P.ren (KRen.lift KRen.wk j)).openAt (.var .top) = P := by
    rw [Con.openAt,Con.ren_sub]
    refine Eq.trans ?_ (Con.sub_id P)
    congr 1
    funext i x
    cases x <;> rfl
  change Ranked r _ _ ((P.ren (KRen.lift KRen.wk j)).openAt (.var .top)) at step
  rwa [eq] at step

theorem bindTyping {P Q : Con (L ++ K) .star} (ok : Bounded r L)
    (fit : P.Fits r) (h : Ranked r [P] m Q) :
    Ranked r [bind K L P] m (bind K L Q) := by
  induction L with
  | nil => exact h
  | cons j L ih =>
    have hj := ok j List.mem_cons_self
    exact ih (P := .all j P) (Q := .all j Q)
      (fun k hk => ok k (List.mem_cons_of_mem _ hk)) ⟨hj,fit⟩ (generalizeOne fit h hj)

theorem specialize {A : Con (L ++ K) .star} {B : Con L .star} {s : KSub K K}
    (eq : (A.sub (under s L)).Conv (B.ren (localRen L K))) :
    ((bind K L A).sub s).Conv ((close B).ren (fromEmpty K)) := by
  induction L with
  | nil => exact eq
  | cons j L ih => exact ih (A := .all j A) (B := .all j B) (.all eq)

end TLCA12.Offset.Palette
