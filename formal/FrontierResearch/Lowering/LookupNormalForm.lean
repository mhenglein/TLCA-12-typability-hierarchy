import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.NormalInversion

/-! Normal forms for one variable lookup in an unrestricted Fω derivation.

The declaration itself is kept fixed.  `Elim` records only its direct use,
universal elimination, and conversion.  `NormalUse` additionally permits the
leading universal introductions which can surround a lookup.  This is a
proof-level normal form, with no first-order or closedness assumptions.
-/
namespace FrontierResearch.Lowering.LookupNormalForm

open Problem5 Problem5.Omega
open ConversionCore LocalKinding LocalSubstitution
open FiniteClients (oneSub)

/-- A lookup after dropping all administrative generalizations. -/
inductive Elim (d : List Kind) (A : Ty) : Ty → Prop where
  | base : Elim d A A
  | inst : Elim d A (.all q b) → HasKind d a q → Elim d A (instantiate b a)
  | conv : Elim d A t → Conv t u → HasKind d u .star → Elim d A u

/-- A lookup may still have a leading universal introduction.  The conversion
in the `gen` constructor is deliberately part of the normal form. -/
inductive NormalUse : List Kind → Ty → Ty → Prop where
  | elim : Elim d A t → NormalUse d A t
  | gen : NormalUse (q :: d) (A.rename Nat.succ) b →
      Conv (.all q b) t → HasKind d t .star → NormalUse d A t

namespace Elim

/-- Transport an elimination through a kind-correct constructor substitution. -/
theorem transport (h : Elim d A t) (hs : Valid d e s) :
    Elim e (A.subst s) (t.subst s) := by
  induction h generalizing e s with
  | base => exact .base
  | inst h ha ih =>
      rw [instSub]
      exact .inst (ih hs) (kind_subst ha hs)
  | conv h cv hk ih =>
      exact .conv (ih hs) (Rigid.raw_sub cv s) (kind_subst hk hs)

/-- The one-binder substitution used to cancel a leading generalization. -/
theorem substitute (h : Elim (q :: d) (A.rename Nat.succ) t)
    (ha : HasKind d a q) : Elim d A (t.subst (oneSub a)) := by
  have hs : Valid (q :: d) d (oneSub a) := single_valid ha
  have out := h.transport hs
  simpa only [StateTransition.drop_rename] using out

end Elim

namespace NormalUse

/-- Add one leading universal introduction to a normal lookup. -/
theorem all (h : NormalUse (q :: d) (A.rename Nat.succ) b)
    (cv : Conv (.all q b) t) (ht : HasKind d t .star) : NormalUse d A t :=
  .gen h cv ht

/-- Add a final conversion to an already-normal lookup. -/
theorem conv (h : NormalUse d A t) (cv : Conv t u) (hk : HasKind d u .star) :
    NormalUse d A u := by
  induction h with
  | elim h => exact .elim (.conv h cv hk)
  | gen h prior _ ih => exact .gen h (prior.trans cv) hk

/-- Transport a normal lookup through a kind-correct constructor substitution. -/
theorem transport (h : NormalUse d A t) (hs : Valid d e s) :
    NormalUse e (A.subst s) (t.subst s) := by
  induction h generalizing e s with
  | elim h => exact .elim (h.transport hs)
  | @gen q d b t A h cv hk ih =>
      have lifted := ih (lift_valid hs)
      have decl : (A.rename Nat.succ).subst (liftSub s) =
          (A.subst s).rename Nat.succ := by
        rw [ConversionCore.tySR, ConversionCore.tyRS]
        rfl
      rw [decl] at lifted
      refine .gen lifted ?_ (kind_subst hk hs)
      simpa only [Ty.subst] using Rigid.raw_sub cv s

/-- Cancel one leading generalization by substituting its actual argument. -/
theorem substitute (h : NormalUse (q :: d) (A.rename Nat.succ) t)
    (ha : HasKind d a q) : NormalUse d A (t.subst (oneSub a)) := by
  have hs : Valid (q :: d) d (oneSub a) := single_valid ha
  have out := h.transport hs
  simpa only [StateTransition.drop_rename] using out

/-- Eliminate a leading universal from a normal lookup.  If that universal
was introduced by `gen`, substitute its actual argument through the proof. -/
theorem inst (h : NormalUse d A (.all q b)) (ha : HasKind d a q) :
    NormalUse d A (instantiate b a) := by
  cases h with
  | elim core => exact .elim (.inst core ha)
  | @gen r d b₀ t A inner cv hk =>
      obtain ⟨rfl, body⟩ := NormalInversion.all_parts cv.sym
      have canceled := NormalUse.substitute inner ha
      have hb : HasKind (q :: d) b .star := by
        cases hk with
        | all hb => exact hb
      exact NormalUse.conv canceled (Rigid.raw_sub body (oneSub a)).sym
        (LocalKinding.kind_inst hb ha)

end NormalUse

private theorem lookup_gen {g : List Ty} {i : Nat} {A : Ty}
    (h : g[i]? = some A) :
    (g.map (Ty.rename Nat.succ))[i]? = some (A.rename Nat.succ) := by
  rw [List.getElem?_map]
  exact Option.map_eq_some_iff.mpr ⟨A, h, rfl⟩

/-- Every unrestricted variable derivation has the normal lookup shape. -/
theorem of_hasType (h : HasType d g m t) (subject : m = .var i)
    (look : g[i]? = some A) : NormalUse d A t := by
  induction h generalizing i A with
  | var actual _ =>
      cases subject
      obtain rfl := Option.some.inj (actual.symm.trans look)
      exact .elim .base
  | lam => cases subject
  | app => cases subject
  | @gen q d g m b hgen ih =>
      cases subject
      apply NormalUse.gen (ih (i := i) (A := A.rename Nat.succ)
        rfl (lookup_gen look))
      · exact .refl
      · exact .all (LocalKinding.proper hgen)
  | @inst d g m k b a h harg ih =>
      exact NormalUse.inst (ih (i := i) (A := A) subject look) harg
  | conv h cv hk ih =>
      exact .conv (ih (i := i) (A := A) subject look) cv hk

end FrontierResearch.Lowering.LookupNormalForm
