import FrontierResearch.Lowering.OpenObservations
import FrontierResearch.Lowering.PointwiseCalls

/-! Compute a first-order scheme from the normalized source declaration.
After opening all leading universals, walk down arrows and collect each
different variable-headed leaf once. A quantifier inside a leaf's constructor
arguments is allowed. A quantifier encountered by the arrow walk is excluded. -/
namespace FrontierResearch.Lowering.ObservationBody

open Problem5 Problem5.Omega ConversionNormal ConversionKeys ObserverPairs
open OpenObservations SchemeObservation LocalColumns

/-- A prefix in de Bruijn context order and the remaining type. -/
def peel (ks : List Kind) : Ty → List Kind × Ty
  | .all k b => peel (k :: ks) b
  | t => (ks, t)

theorem peel_spec (hb : HasKind ks b .star) (nb : BetaNormal b) :
    HasKind (peel ks b).1 (peel ks b).2 .star ∧ BetaNormal (peel ks b).2 ∧
      quantify (peel ks b).1 (peel ks b).2 = quantify ks b := by
  induction b generalizing ks with
  | all k b ih =>
    cases hb with | all h => cases nb with | all n => exact ih h n
  | var | arr | app | abs => exact ⟨hb, nb, rfl⟩

/-- The test examines only nodes reached by following type arrows. It is
used on a proper β-normal body after its leading universals have been opened. -/
def allowed : Ty → Bool
  | .all _ _ => false
  | .arr l r => allowed l && allowed r
  | _ => true

private def leaves : Ty → List Ty
  | .arr a b => leaves a ++ leaves b
  | t => [t]

/-- One slot per distinct normal leaf, in order of first occurrence. -/
def atoms (b : Ty) : List Ty := (leaves b).eraseDups

def pattern (slots : List Ty) : Ty → Ty
  | .arr a b => .arr (pattern slots a) (pattern slots b)
  | t => .var (slots.idxOf t)

def scheme (b : Ty) : Ty := independent (atoms b).length (pattern (atoms b) b)

/-- The input is the source declaration alone, including its kinding proof.
A successful test returns the common declaration before any client is read. -/
def candidate (ka : HasKind [] a .star) : Option Ty :=
  let b := (peel [] (key ka).val).2
  if allowed b then some (scheme b) else none

private theorem head_normal (sp : LookupHeads.HeadSpine ks j h k t) (nt : BetaNormal t) :
    HeadNeutral t := by
  induction sp with
  | var => exact .var
  | applied _ _ ih => cases nt with | app nf na _ => exact .app (ih nf) na

private theorem leaf_info (hb : HasKind ks b .star) (nb : BetaNormal b) (ok : allowed b = true) :
    ∀ t ∈ leaves b, HasKind ks t .star ∧ BetaNormal t ∧ HeadNeutral t := by
  induction b with
  | var j =>
    intro t h; obtain rfl := List.mem_singleton.mp h
    exact ⟨hb, nb, .var⟩
  | arr a b ia ib =>
    cases hb with | arr ka kb =>
      cases nb with | arr na nb =>
        have both := Bool.and_eq_true_iff.mp ok
        intro t mem
        rcases List.mem_append.mp mem with l | r
        · exact ia ka na both.1 t l
        · exact ib kb nb both.2 t r
  | all => cases ok
  | abs => cases hb
  | app f x _ _ =>
    intro t mem; obtain rfl := List.mem_singleton.mp mem
    rcases LookupHeads.omega_proper_cases nb hb with ⟨_,_,bad⟩ | ⟨_,_,bad⟩ | ⟨_,_,sp⟩
    · cases bad
    · cases bad
    · exact ⟨hb, nb, head_normal sp nb⟩

/-- All slots are proper rigid heads in the original, open kind context. -/
theorem atom_info (hb : HasKind ks b .star) (nb : BetaNormal b) (ok : allowed b = true)
    (i : Fin (atoms b).length) :
    HasKind ks ((atoms b).get i) .star ∧ BetaNormal ((atoms b).get i) ∧ HeadNeutral ((atoms b).get i) :=
  leaf_info hb nb ok _ (List.mem_eraseDups.mp (List.get_mem _ _))

/-- Two slots agree up to constructor conversion exactly when they have
the same index. Comparison happens while all prefix variables are fresh. -/
theorem atoms_separate (hb : HasKind ks b .star) (nb : BetaNormal b) (ok : allowed b = true)
    (i j : Fin (atoms b).length) (cv : Conv ((atoms b).get i) ((atoms b).get j)) : i = j := by
  have eq := same_normal (atom_info hb nb ok i).2.1 (atom_info hb nb ok j).2.1 cv
  have atIdx := congrArg (atoms b).idxOf eq
  have nodup := PointwiseCalls.distinct_keys (leaves b)
  apply Fin.ext
  exact ((List.Nodup.idxOf_getElem nodup i.val i.isLt).symm.trans atIdx).trans
    (List.Nodup.idxOf_getElem nodup j.val j.isLt)

private theorem single_slot {xs : List Ty} (mem : a ∈ xs) :
    Ordinary (.var (xs.idxOf a)) ∧ HasKind (List.replicate xs.length .star) (.var (xs.idxOf a)) .star ∧
    (Ty.var (xs.idxOf a)).subst (atIndex xs.get) = a := by
  have lt := List.idxOf_lt_length_of_mem mem
  refine ⟨.var, .var (by simp [lt]), ?_⟩
  exact (atIndex_eq xs.get ⟨_, lt⟩).trans (List.getElem_idxOf lt)

private theorem represent (b : Ty) (slots : List Ty) (covers : ∀ x ∈ leaves b, x ∈ slots) :
    Ordinary (pattern slots b) ∧ HasKind (List.replicate slots.length .star) (pattern slots b) .star ∧
    (pattern slots b).subst (atIndex slots.get) = b := by
  induction b with
  | arr a b ia ib =>
    have l := ia (fun x hx => covers x (List.mem_append_left _ hx))
    have r := ib (fun x hx => covers x (List.mem_append_right _ hx))
    exact ⟨.arr l.1 r.1, .arr l.2.1 r.2.1, by simp only [pattern, Ty.subst, l.2.2, r.2.2]⟩
  | var | all | abs | app => exact single_slot (covers _ (.head _))

theorem pattern_spec (b : Ty) :
    Ordinary (pattern (atoms b) b) ∧
    HasKind (List.replicate (atoms b).length .star) (pattern (atoms b) b) .star ∧
    (pattern (atoms b) b).subst (atIndex (atoms b).get) = b :=
  represent b (atoms b) (fun _ mem => List.mem_eraseDups.mpr mem)

private theorem kind_first (o : Ordinary t) (k : HasKind d t .star) : F1.HasKind d t .star := by
  induction o with
  | var => cases k with | var look => exact .var look
  | arr _ _ il ir => cases k with | arr l r => exact .arr (il l) (ir r)

theorem scheme_kind (b : Ty) : F1.HasKind [] (scheme b) .star := by
  have spec := pattern_spec b
  apply FiniteClients.closeSlots_kind
  simpa using kind_first spec.1 spec.2.1

/-- The inferred scheme recovers the original closed declaration by one
Fω variable lookup. This direction applies to arbitrary suppliers and clients. -/
theorem recovers (ka : HasKind [] a .star) (found : candidate ka = some p) :
    F1.HasKind [] p .star ∧ HasType [] [p] (.var 0) a := by
  let n := key ka
  let b := (peel [] n.val).2
  have info := peel_spec (LocalKinding.key_kind ka) n.property.1
  change (if allowed b then some (scheme b) else none) = some p at found
  split at found
  next ok =>
    cases found
    have kp := scheme_kind b
    have old := specialize (d := []) (fun i => (atom_info info.1 info.2.1 ok i).1)
      (F1.Embedding.hasKind_embed kp)
    rw [(pattern_spec b).2.2, info.2.2] at old
    exact ⟨kp, .conv old n.property.2.sym ka⟩
  next => cases found

end FrontierResearch.Lowering.ObservationBody
