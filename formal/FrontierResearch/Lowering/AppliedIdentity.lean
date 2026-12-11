import FrontierResearch.Lowering.FixedConsumer
import FrontierResearch.Lowering.TransportBoundaryMap

/-! One declaration of the identity can specialize a polymorphic argument
and also act as identity on an argument of any proper type. -/
namespace FrontierResearch.Lowering.AppliedIdentity

open Problem5 Problem5.Omega Subject SubjectPreservation FixedConsumer

private abbrev unary := Kind.arr .star .star

/-- ∀A.∀F. (∀Z.F Z) → F A, with F of kind ★→★. -/
def scheme : Ty :=
  .all .star (.all unary (.arr (.all .star (.app (.var 1) (.var 0))) (.app (.var 0) (.var 1))))

/-- Read an argument polymorphic in Z at the selected type A. -/
theorem identity_scheme : F1.HasType d g Term.identity scheme := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  have kdom : F1.HasKind (unary :: .star :: d) (.all .star (.app (.var 1) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  apply F1.HasType.lam kdom
  exact .inst (.var rfl kdom) (.var (i := 1) rfl)

private theorem undo (t a : Ty) : instantiate (t.rename Nat.succ) a = t := by
  unfold instantiate
  rw [ConversionCore.tySR]
  exact ConversionCore.tyIdentity t

/-- Any proper index and unary first-order type family can be selected by the same declaration. -/
theorem family (head : F1.HasType d g m scheme) (index : F1.HasKind d a .star)
    (familyKind : F1.HasKind d f unary) :
    F1.HasType d g m (.arr (.all .star (.app (f.rename Nat.succ) (.var 0))) (.app f a)) := by
  have h := F1.HasType.inst (.inst head index) familyKind
  change F1.HasType d g m (.arr (.all .star (.app (f.rename Nat.succ) (.var 0)))
    (.app f (instantiate (a.rename Nat.succ) f))) at h
  rwa [undo] at h

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

/-- The asymmetric type V is a genuine bare result of a lookup at this scheme. -/
theorem asymmetric (head : F1.HasType d g m scheme) : F1.HasType d g m V := by
  have kd : F1.HasKind d (.abs .star (.arr (.var 0) (.var 0))) unary := .abs (.arr (.var rfl) (.var rfl))
  have h := family head ku kd
  apply F1.HasType.conv h _ (.arr ku (.arr ku ku))
  exact .arr (.all (.beta (.arr (.var rfl) (.var rfl)) (.var rfl) (.arr (.var rfl) (.var rfl))))
    (.beta (.arr (.var rfl) (.var rfl)) ku (.arr ku ku))

private theorem const_beta (kt : F1.HasKind d t .star) (ka : F1.HasKind d a .star) :
    F1.Conv d .star (.app (.abs .star (t.rename Nat.succ)) a) t := by
  have shifted : F1.HasKind (.star :: d) (t.rename Nat.succ) .star :=
    F1.Boundary.kind_rename kt (fun {_ _} h => h)
  have kb : F1.HasKind d (instantiate (t.rename Nat.succ) a) .star := (undo t a).symm ▸ kt
  simpa only [undo] using (F1.Conv.beta shifted ka kb)

/-- Applied to any already typed argument, a term at this scheme preserves its exact result. -/
theorem call (head : F1.HasType d g m scheme) (arg : F1.HasType d g v t) :
    F1.HasType d g (.app m v) t := by
  have kt := F1.Boundary.typing_is_proper arg
  have shifted := TransportBoundaryMap.rename_typing arg (r := Nat.succ) (e := .star :: d) (fun {_ _} h => h)
  have kshift := F1.Boundary.typing_is_proper shifted
  let f := Ty.abs .star (t.rename Nat.succ)
  have kf : F1.HasKind d f unary := .abs kshift
  have h := family head ku kf
  have left : F1.Conv (.star :: d) .star (.app (f.rename Nat.succ) (.var 0)) (t.rename Nat.succ) := by
    simpa only [f,Ty.rename,ConversionCore.tyRR,upRen] using
      (const_beta kshift (F1.HasKind.var (i := 0) (by rfl)))
  have general : F1.HasType d g v (.all .star (.app (f.rename Nat.succ) (.var 0))) :=
    .gen (.conv shifted left.sym (F1.conv_wellKinded left).1)
  exact .conv (.app h general) (const_beta kt ku) kt

/-- Every exact typing of the actual identity call can be restored using this declaration. -/
theorem restore_call (head : F1.HasType d g m scheme) (wf : WellFormed d g)
    (old : F1.HasType d g (.app Term.identity v) t) : F1.HasType d g (.app m v) t :=
  call head (typing_step old wf (Step.beta (.var 0) v))

/-- One variable at this declaration can act as identity on any argument,
yet cannot be passed bare at the usual identity type, even in Fω. -/
theorem cannot_supply_unit : ¬ HasType [] [scheme] (.var 0) U := by
  intro claimed
  have id : F1.HasType [] [] Term.identity scheme := identity_scheme
  have x : F1.HasType [] [scheme] (.var 0) scheme := .var rfl (F1.Boundary.typing_is_proper id)
  exact identity_demands_incompatible (F1.Embedding.hasType_embed id) claimed
    (F1.Embedding.hasType_embed (asymmetric x))

/-- Replace the two uses of I in a fixed consumer h I (I y) by one shared
binder x at scheme. The consumer h and argument y may be arbitrary open terms. -/
def mixedBody (h y : Term) : Term :=
  .app (.app (rename Nat.succ h) (.var 0)) (.app (.var 0) (rename Nat.succ y))

theorem mixed_at (head : F1.HasType d g h (.arr V (.arr t r))) (arg : F1.HasType d g y t) :
    F1.HasType d g (.app (.lam (mixedBody h y)) Term.identity) r := by
  have supplier : F1.HasType d g Term.identity scheme := identity_scheme
  have ks := F1.Boundary.typing_is_proper supplier
  have x : F1.HasType d (scheme :: g) (.var 0) scheme := .var rfl ks
  exact .app (.lam ks (.app (.app (typing_weaken_head head scheme) (asymmetric x))
    (call x (typing_weaken_head arg scheme)))) supplier

private def calls : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 2) (calls n)

/-- Below x, introduce h and y, pass x bare to h, and apply x n times to y. -/
def localBody (n : Nat) : Term := .lam (.lam (.app (.app (.var 1) (.var 2)) (calls n)))

/-- A locally bound consumer can keep its prescribed asymmetric domain through
arbitrarily many calls on the same x. The whole program is closed as a raw term. -/
theorem local_at (n : Nat) (kt : F1.HasKind d t .star) (kr : F1.HasKind d r .star) :
    F1.HasType d g (.app (.lam (localBody n)) Term.identity) (.arr (.arr V (.arr t r)) (.arr t r)) := by
  let consumer := Ty.arr V (.arr t r)
  have kh : F1.HasKind d consumer .star := .arr (.arr ku (.arr ku ku)) (.arr kt kr)
  have supplier : F1.HasType d g Term.identity scheme := identity_scheme
  have ks := F1.Boundary.typing_is_proper supplier
  let env := t :: consumer :: scheme :: g
  have x : F1.HasType d env (.var 2) scheme := .var rfl ks
  have h : F1.HasType d env (.var 1) consumer := .var rfl kh
  have repeatCall : F1.HasType d env (calls n) t := by
    induction n with
    | zero => exact .var rfl kt
    | succ _ ih => exact call x ih
  exact .app (.lam ks (.lam kh (.lam kt (.app (.app h (asymmetric x)) repeatCall)))) supplier

theorem local_outside (n : Nat) : SaturatedCalls.Mixed.check 0 (localBody n) = false := rfl

end FrontierResearch.Lowering.AppliedIdentity
