import TLCA12.SpectrumStop

/-! One selector for each source variable, acting at its residual
kind rather than necessarily at the variable's original kind. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite

variable {V W : List Kind} {C : Type} {j : Kind} {r : Nat} {cs : List C}

abbrev rowKind (r : Nat) (cs : List C) (j : Kind) := Choice.arity (find r j).1 cs
def names (r : Nat) (cs : List C) (V : List Kind) := V.map (rowKind r cs)

def index (r : Nat) (cs : List C) : {V : List Kind} → {j : Kind} → KVar V j →
    KVar (names r cs V) (rowKind r cs j)
  | _ :: _, _, .top => .top
  | _ :: _, _, .old x => .old (index r cs x)

theorem small (r : Nat) (cs : List C) (j : Kind) : (rowKind r cs j).order ≤ r+1 :=
  Nat.le_trans (Choice.low _ _) (Nat.succ_le_succ (find r j).2.bound)

variable [DecidableEq C]

def imagesAt (r : Nat) (cs : List C) (c : C) (W : List Kind) :
    (V : List Kind) → KSub (names r cs V) W
  | [] => fun ⦃_⦄ x => nomatch x
  | j :: V => fun ⦃_⦄ x => match x with
    | .top => Choice.projection (find r j).1 cs c W
    | .old y => imagesAt r cs c W V y

theorem read (x : KVar V j) (c : C) :
    imagesAt r cs c W V (index r cs x) = Choice.projection (find r j).1 cs c W := by
  induction x with
  | top => rfl
  | old _ ih => exact ih

theorem fits (r : Nat) (cs : List C) (c : C) :
    KSub.Fits (r+1) (imagesAt r cs c W V) := by
  induction V with
  | nil => intro _ x; cases x
  | cons j V ih =>
    intro k x h
    cases x with
    | top =>
      exact (Choice.chooseFits c cs (Con.dummy_fits W (Nat.le_succ _))).mono
        (Nat.succ_le_succ (find r j).2.bound)
    | old y => exact ih y h

def action (r : Nat) (cs : List C) (V : List Kind) :
    Action (letters C) (r+1) (names r cs V) :=
  ⟨fun c => imagesAt r cs c _ V, fits r cs, fun _ _ h => (h trivial).elim⟩

end TLCA12.Offset.Spectrum
