import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.GenericTraceBoundary

/-! Read a consumer domain before its parameter is specialized. A concrete
argument needs only the distinct columns at its own call. The first-order
selector witnesses come from normalized source inputs, and an executable
producer check supplies the target argument judgment. -/
namespace FrontierResearch.Lowering.GenericInterfaceSelectorsSource

open Problem5 Problem5.Omega OmegaTrace GenericInterface GenericInterfaceSelectors
open ConversionKeys LocalKinding LocalProjection FiniteClients TransportFamily
open TransportBoundaryMap (relabel)
open TransportFamilyRead (Family)

/-- Pad a group back to its first occurrence among the original inputs. -/
def firstOriginal {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (j : Fin (keys hv).length) : Fin n :=
  let originals := List.ofFn (fun i => (key (hv i)).val)
  have mem : (keys hv).get j ∈ originals := List.mem_eraseDups.mp (List.get_mem _ _)
  ⟨originals.idxOf ((keys hv).get j), by simpa only [originals, List.length_ofFn] using List.idxOf_lt_length_of_mem mem⟩

theorem original_value {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind)
    (j : Fin (keys hv).length) : (key (hv (firstOriginal hv j))).val = (keys hv).get j := by
  let originals := List.ofFn (fun i => (key (hv i)).val)
  have mem : (keys hv).get j ∈ originals := List.mem_eraseDups.mp (List.get_mem _ _)
  have bound : (firstOriginal hv j).val < originals.length := by simp [originals]
  have h : originals[(firstOriginal hv j).val]'bound = (keys hv).get j :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
  rw [show originals[(firstOriginal hv j).val]'bound =
    (key (hv (firstOriginal hv j))).val from List.getElem_ofFn _] at h
  exact h

/-- Two columns use exactly the same selector coordinate iff their actual
unary constructors are convertible in Fω. -/
theorem coordinate_iff {v : Fin n → Ty} (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (i j : Fin n) :
    firstOriginal hv (column hv i) = firstOriginal hv (column hv j) ↔ Conv (v i) (v j) := by
  constructor
  · intro eq
    apply (key_eq_iff (hv i) (hv j)).mp
    have val (a : Fin n) : (key (hv (firstOriginal hv (column hv a)))).val = (key (hv a)).val :=
      (original_value hv _).trans (column_value hv _)
    exact (val i).symm.trans ((congrArg (fun a => (key (hv a)).val) eq).trans (val j))
  · intro eq
    exact congrArg (firstOriginal hv) ((same_column_iff hv i j).mpr eq)

def sourceDecl (q : Kind) (a r : Ty) := Ty.all q (.arr a (r.rename Nat.succ))

def checkArgument (z : Family (q :: d)) (hx : HasKind d x q) (hr : HasKind d r .star) (p : Term) :=
  let atCall := fun i => kind_inst (z.kind i) hx
  let ys := keys atCall
  let e := relabel (column atCall) z.pattern
  let f := consumerScheme z.inputs.length z.pattern (ofKind hr).target
  SchemeIntro.checkAt (List.replicate ys.length .star ++ d.map cut) [renameDepth ys.length f] p (e.first ys 0)

/-- Inputs are the source function's argument family, the ordinary type
argument and result, their kinds, and the raw argument term. -/
def inferCall (ha : HasKind (q :: d) a .star) (hx : HasKind d x q) (hr : HasKind d r .star) (p : Term) :
    Option Ty := do
  let z ← TransportFamilyRead.recover ha
  if checkArgument z hx hr p then
    return .arr (consumerScheme z.inputs.length z.pattern (ofKind hr).target) (ofKind hr).target
  else none

theorem lower_call (ha : HasKind (q :: d) a .star) (hx : HasKind d x q) (hr : HasKind d r .star)
    (arg : Trace d [sourceDecl q a r] p (instantiate a x)) (ok : inferCall ha hx hr p = some target) :
    HasType d [] (.lam (.app (.var 0) p)) (.arr (sourceDecl q a r) r) ∧
    F1.HasType (d.map cut) [] (.lam (.app (.var 0) p)) target := by
  constructor
  · have sk : HasKind d (sourceDecl q a r) .star :=
      .all (.arr ha (ProducersSyntax.omega_rename (r := Nat.succ) hr (fun {_ _} look => look)))
    have use := HasType.app (HasType.inst (HasType.var (g := [sourceDecl q a r]) (i := 0) rfl sk) hx) arg.typing
    have undo : instantiate (r.rename Nat.succ) x = r := by
      unfold instantiate
      rw [ConversionCore.tySR]
      exact ConversionCore.tyIdentity r
    change HasType d [sourceDecl q a r] _ (instantiate (r.rename Nat.succ) x) at use
    rw [undo] at use
    exact .lam sk use
  · obtain ⟨z,_,yes⟩ := Option.bind_eq_some_iff.mp ok
    split at yes
    next h =>
      cases yes
      let actual := fun i => kind_inst (z.kind i) hx
      let e := relabel (column actual) z.pattern
      let f := consumerScheme z.inputs.length z.pattern (ofKind hr).target
      have fk : F1.HasKind (d.map cut) f .star := consumer_kind _ _ (ofKind_kind hr)
      have hp : F1.HasType (d.map cut) [f] p (lowScheme (keys actual) e) :=
        Producers.generalize_many (keys actual).length (SchemeIntro.checkAt_sound h)
      exact .lam fk (apply_padded_consumer (zs := z.inputs) z.pattern (column actual)
        (firstOriginal actual) (.var (i := 0) rfl fk) hp)
    next => contradiction

private abbrev U := Rigid.unitTy
private abbrev B := Inhabitation.independentType
private theorem uk : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem bk : HasKind d B .star := .all (.all (.arr (.var rfl) (.var rfl)))
private theorem sk : HasKind [.star] GenericTraceBoundary.family .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs uk)))

private abbrev rawInputs := [Ty.abs .star (.var 1), Ty.abs .star U]
private def identityFamily : Family [.star] where
  inputs := rawInputs
  kind := by
    intro i
    obtain ⟨i,hi⟩ := i
    match i with
    | 0 => exact .abs (.var rfl)
    | 1 => exact .abs uk
    | n+2 => exact False.elim (by change n + 2 < 2 at hi; omega)
  pattern := .arr (.slot 0) (.slot 1)

private theorem read_identity : TransportFamilyRead.recover sk = some identityFamily := by
  unfold TransportFamilyRead.recover
  rw [key_of_normal sk ((isNormal_iff _).mp rfl) .refl]
  rfl

private theorem checks_identity : checkArgument identityFamily (uk : HasKind [] U .star) bk Term.identity = true := by
  let actual := fun (i : Fin 2) => kind_inst (identityFamily.kind i) (uk : HasKind [] U .star)
  have val (i : Fin 2) : (key (actual i)).val = .abs .star U := by
    apply key_of_normal _ ((isNormal_iff _).mp rfl)
    obtain ⟨j,hj⟩ := i
    match j with
    | 0 | 1 => exact .refl
    | n+2 => exact False.elim (by omega)
  have rows : (fun i => (key (actual i)).val) = (fun _ : Fin 2 => Ty.abs .star U) := funext val
  have grouped : keys actual = [.abs .star U] := by unfold keys; rw [rows]; rfl
  let f := consumerScheme 2 identityFamily.pattern (ofKind (bk : HasKind [] B .star)).target
  change SchemeIntro.checkAt (List.replicate (keys actual).length .star ++ []) [renameDepth (keys actual).length f]
    Term.identity (.arr (.var (0 + (keys actual).idxOf (key (actual 0)).val)) (.var (0 + (keys actual).idxOf (key (actual 1)).val))) = true
  rw [grouped, val 0, val 1]
  rfl

/-- Execute the source-only rule on the exact closed subject and declaration
that made the fixed reader return an empty arrow. -/
theorem repaired_closed_call :
    ∃ t, inferCall sk (uk : HasKind [] U .star) bk Term.identity = some t ∧
      HasType [] [] GenericTraceBoundary.subject (.arr GenericTraceBoundary.carrier B) ∧
      F1.HasType [] [] GenericTraceBoundary.subject t := by
  let arg := GenericTraceBoundary.producer [GenericTraceBoundary.carrier]
  have yes : (inferCall sk (uk : HasKind [] U .star) bk Term.identity).isSome = true := by
    rw [inferCall, read_identity]
    change (if checkArgument identityFamily uk bk Term.identity then some _ else none : Option Ty).isSome = true
    rw [checks_identity]
    rfl
  obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨t,ok,lower_call sk uk bk arg ok⟩

end FrontierResearch.Lowering.GenericInterfaceSelectorsSource
