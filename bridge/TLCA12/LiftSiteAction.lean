import TLCA12.LiftSiteChoice
import TLCA12.LiftSiteTrim

/-! Each source variable of kind j gets a fresh variable of the
curried projection kind j → ... → j. All variables select the same
color. The auxiliary alphabet has no independent pair. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme Choice

variable {K W : List Kind} {C : Type} {i : Nat} {j : Kind} {cs : List C}

def selectors (cs : List C) (K : List Kind) := K.map fun j => arity j cs

def name (cs : List C) : {K : List Kind} → {j : Kind} → KVar K j →
    KVar (selectors cs K) (arity j cs)
  | _ :: _, _, .top => .top
  | _ :: _, _, .old x => .old (name cs x)

variable [DecidableEq C]

def row (cs : List C) (c : C) (W : List Kind) :
    (K : List Kind) → KSub (selectors cs K) W
  | [] => fun ⦃_⦄ x => nomatch x
  | j :: K => fun ⦃_⦄ x => match x with
    | .top => projection j cs c W
    | .old y => row cs c W K y

theorem readRow (x : KVar K j) (c : C) :
    row cs c W K (name cs x) = projection j cs c W := by
  induction x with
  | top => rfl
  | old _ ih => exact ih

theorem rowFits (b : Bounded i K) (c : C) :
    KSub.Fits (i+1) (row cs c W K) := by
  induction K with
  | nil => intro _ x; cases x
  | cons j K ih =>
    intro k x h
    cases x with
    | top =>
      exact (chooseFits c cs (Con.dummy_fits W (Nat.le_succ j.order))).mono
        (Nat.succ_le_succ (b j List.mem_cons_self))
    | old y => exact ih (fun k hk => b k (List.mem_cons_of_mem _ hk)) y h

def action (cs : List C) (b : Bounded i K) :
    Action (letters C) (i+1) (selectors cs K) :=
  ⟨fun c => row cs c _ K,fun c => rowFits b c,fun _ _ h => (h trivial).elim⟩

end TLCA12.Offset.LiftSite
