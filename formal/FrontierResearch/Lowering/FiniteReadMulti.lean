import FrontierResearch.Lowering.LocalShared

/-! Read all occurrences of the bound H in a finite scheme. The first
appearance of an input determines its index. The caller normalizes the
whole type before reading when indices must respect beta-conversion. -/
namespace FrontierResearch.Lowering.FiniteReadMulti

open Problem5 Problem5.Omega Finite LocalShared

def observations (depth : Nat) : Ty → List Ty
  | .arr a b => observations depth a ++ observations depth b
  | .all .star b => observations (depth + 1) b
  | .app (.var i) g => if i = depth then [g] else []
  | _ => []

private def indexOf (xs : List Ty) (g : Ty) (h : g ∈ xs) : Fin xs.length :=
  ⟨xs.idxOf g, List.idxOf_lt_length_of_mem h⟩

private def parse (xs : List Ty) (depth : Nat) : Ty → Option (SlotExpr xs)
  | .arr a b => do return .arr (← parse xs depth a) (← parse xs depth b)
  | .all .star b => (parse xs (depth + 1) b).map .all
  | .app (.var i) g =>
    if i = depth then
      if h : g ∈ xs then some (.slot (indexOf xs g h)) else none
    else none
  | _ => none

private def inputsOK (xs : List Ty) : Bool :=
  xs.all (fun g => Representability.inferKind [] g == some unaryKind)

private theorem input_kind {xs : List Ty} (h : inputsOK xs = true) (i : Fin xs.length) :
    F1.HasKind [] (xs.get i) unaryKind := by
  apply Representability.infer_iff.mp
  exact eq_of_beq (List.all_eq_true.mp h _ (xs.get_mem i))

/-- Validate the reconstructed body before returning a specification. -/
private def assemble (xs : List Ty) (b : Ty) : Option Spec :=
  if hk : inputsOK xs = true then
    match parse xs 0 b with
    | some e => if e.omega xs 0 = b then some ⟨xs, input_kind hk, e⟩ else none
    | none => none
  else none

def readNormal : Ty → Option Spec
  | .all k b => if k = highKind then assemble (observations 0 b).eraseDups b else none
  | _ => none

private theorem read_body (k : Kind) (b : Ty) (ok : readNormal (.all k b) = some z) :
    Ty.all k b = z.source ∧ z.inputs = (observations 0 b).eraseDups := by
  by_cases hk : k = highKind
  · subst k
    simp only [readNormal, if_true, assemble] at ok
    split at ok
    next =>
      cases hp : parse (observations 0 b).eraseDups 0 b with
      | none => simp [hp] at ok
      | some p =>
        simp only [hp] at ok
        split at ok
        next he =>
          cases ok
          exact ⟨congrArg (Ty.all highKind) he.symm, rfl⟩
        next => contradiction
    next => contradiction
  · simp [readNormal, hk] at ok

theorem readNormal_sound {n : Ty} {z : Spec} (ok : readNormal n = some z) : n = z.source := by
  cases n with
  | all k b => exact (read_body k b ok).1
  | var | abs | arr | app => contradiction

theorem readNormal_inputs (ok : readNormal (.all k b) = some z) :
    z.inputs = (observations 0 b).eraseDups := (read_body k b ok).2

private theorem observed_mem {xs : List Ty} (e : SlotExpr xs) (n : Nat) :
    ∀ g ∈ observations n (e.omega xs n), g ∈ xs := by
  induction e generalizing n with
  | slot i =>
    intro g hg
    have eq : g = xs.get i := by simpa [SlotExpr.omega, observations] using hg
    exact eq ▸ xs.get_mem i
  | arr a b ia ib =>
    intro g hg
    exact (List.mem_append.mp hg).elim (ia n g) (ib n g)
  | all b ih => exact ih (n+1)

private theorem parse_covered {orig : List Ty} (xs : List Ty) (e : SlotExpr orig) (n : Nat)
    (covers : ∀ g ∈ observations n (e.omega orig n), g ∈ xs) :
    ∃ p, parse xs n (e.omega orig n) = some p ∧ p.omega xs n = e.omega orig n := by
  induction e generalizing n with
  | slot i =>
    have hi := covers (orig.get i) (by simp [SlotExpr.omega, observations])
    refine ⟨.slot (indexOf xs _ hi), by simp only [parse, SlotExpr.omega, if_true, dif_pos hi], ?_⟩
    exact congrArg (Ty.app (.var n)) (List.getElem_idxOf (indexOf xs _ hi).isLt)
  | arr a b ia ib =>
    obtain ⟨a', pa, ea⟩ := ia n (fun x hx => covers x (List.mem_append_left _ hx))
    obtain ⟨b', pb, eb⟩ := ib n (fun x hx => covers x (List.mem_append_right _ hx))
    exact ⟨.arr a' b', by simp [parse, SlotExpr.omega, pa, pb], by simp only [SlotExpr.omega, ea, eb]⟩
  | all b ih =>
    obtain ⟨p, hp, ep⟩ := ih (n+1) covers
    exact ⟨.all p, by simp [parse, SlotExpr.omega, hp], congrArg (Ty.all .star) ep⟩

/-- Unused inputs and duplicate entries in a supplied presentation impose
no obligations on the caller. Readback discovers all the needed indices. -/
theorem readNormal_spec_some (z : Spec) : (readNormal z.source).isSome = true := by
  let b := z.body.omega z.inputs 0
  let xs := (observations 0 b).eraseDups
  have hk : inputsOK xs = true := by
    apply List.all_eq_true.mpr
    intro g hg
    have used := observed_mem z.body 0 g (List.mem_eraseDups.mp hg)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp used
    exact beq_iff_eq.mpr (Representability.infer_iff.mpr (z.kind i))
  obtain ⟨p, hp, ep⟩ := parse_covered xs z.body 0 (fun _ h => List.mem_eraseDups.mpr h)
  change (assemble xs b).isSome = true
  change parse xs 0 b = some p at hp
  change p.omega xs 0 = b at ep
  simp only [assemble, hk, ↓reduceDIte, hp, ep, ↓reduceIte, Option.isSome_some]

def openInput := Ty.all highKind (.app (.var 0) (.abs .star (.var 2)))

theorem open_input_kind : HasKind [.star] openInput .star := .all (.app (.var rfl) (.abs (.var rfl)))

theorem open_input_rejected : readNormal openInput = none := rfl

end FrontierResearch.Lowering.FiniteReadMulti
