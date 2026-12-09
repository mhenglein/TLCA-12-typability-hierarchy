import FrontierResearch.Lowering.GenericInterfaceSelectorsSource

/-! Typing the original implementation of a function between two observed
schemes. Both input and output use the same external unary inputs. A single
check with independent proper variables stands for every observation at once. -/
namespace FrontierResearch.Lowering.PointwiseSource

open Problem5 Problem5.Omega
open ConversionCore LocalKinding FiniteClients LocalColumns TransportFamily
open Finite (SlotExpr)
open ProducersSyntax (omega_rename)

/-- A context entry can be used directly or at one implicit type instance. -/
private inductive Entry (d : List Kind) : Ty → Ty → Prop where
  | same (a : Ty) : Entry d a a
  | inst (hb : HasKind (q :: d) b .star) (hv : HasKind d v q) :
      Entry d (.all q b) (instantiate b v)

private theorem Entry.use (h : Entry d actual wanted) (look : g[i]? = some actual)
    (hk : HasKind d wanted .star) : HasType d g (.var i) wanted := by
  cases h with
  | same => exact .var look hk
  | inst hb hv => exact .inst (.var look (.all hb)) hv

private theorem Entry.shift (h : Entry d actual wanted) (j : Kind) :
    Entry (j :: d) (actual.rename Nat.succ) (wanted.rename Nat.succ) := by
  cases h with
  | same => exact .same _
  | @inst q b v hb hv =>
    rw [instRename]
    apply Entry.inst _ (omega_rename hv (e := j :: d) (r := Nat.succ) (fun {_ _} look => look))
    apply omega_rename hb
    intro i k look
    cases i with
    | zero => exact look
    | succ i => exact look

private abbrev Entries (e : List Kind) (g G : List Ty) (s : Nat → Ty) :=
  ∀ {i : Nat} {a : Ty}, g[i]? = some a → ∃ t, G[i]? = some t ∧ Entry e t (a.subst s)

/-- Simultaneously substitute types and specialize the declarations used
at variable lookups. All six source rules retain their original subject. -/
private theorem transport (h : HasType d g m a) {s : Nat → Ty}
    (hs : LocalSubstitution.Valid d e s) (env : Entries e g G s) :
    HasType e G m (a.subst s) := by
  induction h generalizing e s G with
  | var look hk =>
    obtain ⟨_, ht, inst⟩ := env look
    exact inst.use ht (kind_subst hk hs)
  | lam hk _ ih =>
    apply HasType.lam (kind_subst hk hs)
    apply ih hs
    intro i a look
    cases i with
    | zero =>
      cases look
      exact ⟨_, rfl, .same _⟩
    | succ i => exact env look
  | app _ _ ihF ihU => exact .app (ihF hs env) (ihU hs env)
  | @gen q d g m b _ ih =>
    apply HasType.gen
    apply ih (LocalSubstitution.lift_valid hs)
    intro i t ht
    rw [List.getElem?_map] at ht
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨u, hu, step⟩ := env ha
    refine ⟨u.rename Nat.succ, Finite.map_getElem? _ hu, ?_⟩
    have eq : (a.rename Nat.succ).subst (liftSub s) = (a.subst s).rename Nat.succ := by
      rw [tySR, tyRS]
      rfl
    rw [eq]
    exact step.shift q
  | inst _ hv ih =>
    rw [instSub]
    exact .inst (ih hs env) (kind_subst hv hs)
  | conv _ cv hk ih => exact .conv (ih hs env) (Rigid.raw_sub cv s) (kind_subst hk hs)

/-- Substitute kind-correct constructors throughout an unrestricted term derivation. -/
theorem substitute_types (h : HasType d g m a) (hs : LocalSubstitution.Valid d e s) :
    HasType e (g.map (Ty.subst s)) m (a.subst s) :=
  transport h hs (fun {_ _} look => ⟨_, Finite.map_getElem? _ look, .same _⟩)

/-- Extend the kind context without changing any raw term indices. -/
theorem under_binder (h : HasType d g m a) (q : Kind) :
    HasType (q :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ) := by
  rw [← ConversionNormal.substVarRename]
  apply transport h (fun {i k} look => HasKind.var (d := q :: d) (i := i+1) look)
  intro i a look
  refine ⟨a.rename Nat.succ, Finite.map_getElem? _ look, ?_⟩
  rw [ConversionNormal.substVarRename]
  exact .same _

private theorem rename_var_depth (n i : Nat) : renameDepth n (.var i) = .var (n+i) := by
  induction n with
  | zero => simp [renameDepth]
  | succ n ih => simp [renameDepth, ih, Ty.rename, Nat.succ_add]

private def row {xs : List Ty} (v : Fin xs.length → Ty) (i : Fin xs.length) : Ty :=
  .app (.var 0) ((v i).rename Nat.succ)

private theorem filled_body {xs : List Ty} (v : Fin xs.length → Ty) (e : SlotExpr xs) (n : Nat) :
    fill (atIndex (row v)) n e = body v n e := by
  induction e generalizing n with
  | slot i => simp [fill, atIndex_eq, row, renameDepth_app, rename_var_depth, body]
  | arr _ _ l r => simp only [fill, body, l, r]
  | all _ ih => exact congrArg (Ty.all .star) (ih (n + 1))

private theorem point_body {xs : List Ty} (v : Fin xs.length → Ty) (a : SlotExpr xs) :
    (a.first xs 0).subst (atIndex (row v)) = body v 0 a :=
  (first_subst_fill_at a (atIndex (row v)) 0).trans (filled_body v a 0)

private theorem instantiate_fresh (b : Ty) :
    instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
  unfold instantiate
  rw [tySR]
  refine Eq.trans ?_ (tyIdentity b)
  apply congrArg (fun s => b.subst s)
  funext i
  cases i <;> rfl

/-- A structural check of the raw body at independent output variables. -/
def checkBody {xs : List Ty} (input output : SlotExpr xs) (m : Term) : Bool :=
  SchemeIntro.checkAt (List.replicate xs.length .star) [input.first xs 0] m (output.first xs 0)

private theorem valid_row {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) :
    LocalSubstitution.Valid (List.replicate xs.length .star) (Finite.highKind :: d) (atIndex (row v)) := by
  intro i k hk
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hk
  have hi : i < xs.length := by simpa using bound
  have eq : k = .star := by simpa [List.getElem?_replicate, hi] using hk.symm
  rw [eq]
  let j : Fin xs.length := ⟨i, hi⟩
  show HasKind _ (atIndex (row v) j.val) .star
  rw [atIndex_eq]
  exact .app (.var rfl) (omega_rename (hv j) (fun {_ _} look => look))

/-- A closed producer checked at independent slots also has the original high
scheme. The surrounding term context is arbitrary. -/
theorem source_producer {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (e : SlotExpr xs)
    (checked : SchemeIntro.checkAt (List.replicate xs.length .star) [] p (e.first xs 0) = true) :
    HasType d g p (scheme v e) := by
  apply HasType.gen
  rw [← point_body v e]
  apply transport (F1.Embedding.hasType_embed (SchemeIntro.checkAt_sound checked)) (valid_row hv)
  intro i a look
  simp at look

/-- The identical implementation maps one high scheme to the other for every
well-kinded tuple of external unary inputs, including open and repeated inputs. -/
theorem source_carrier {xs : List Ty} {v : Fin xs.length → Ty}
    (hv : ∀ i, HasKind d (v i) Finite.unaryKind) (input output : SlotExpr xs) (m : Term)
    (checked : checkBody input output m = true) :
    HasType d [] (.lam m) (.arr (scheme v input) (scheme v output)) := by
  apply HasType.lam (scheme_kind hv input)
  apply HasType.gen
  have openBody := F1.Embedding.hasType_embed (SchemeIntro.checkAt_sound checked)
  rw [← point_body v output]
  apply transport openBody (valid_row hv)
  intro i a look
  cases i with
  | zero =>
    cases look
    refine ⟨_, rfl, ?_⟩
    rw [point_body]
    have hk := omega_rename (scheme_kind hv input) (e := Finite.highKind :: d)
      (r := Nat.succ) (fun {_ _} h => h)
    cases hk with
    | all hb =>
      conv => rhs; rw [← instantiate_fresh (body v 0 input)]
      exact .inst hb (.var rfl)
  | succ i => simp at look


/-- Both patterns refer to one list. An observation that occurs only in the
result or at different positions on the two sides has one definite index. -/
structure Interface (d : List Kind) where
  inputs : List Ty
  kind : ∀ i, HasKind d (inputs.get i) Finite.unaryKind
  domain : SlotExpr inputs
  result : SlotExpr inputs

private def splitFamily (z : TransportFamilyRead.Family d) : Option (Interface d) :=
  match z.pattern with
  | .arr a b => some ⟨z.inputs, z.kind, a, b⟩
  | _ => none

private def readPair (d : List Kind) : Ty → Ty → Option (Interface d)
  | .all k a, .all j b => do
    if k != Finite.highKind || j != Finite.highKind then none else
      let z ← TransportFamilyRead.read d (.all Finite.highKind (.arr a b))
      splitFamily z
  | _, _ => none

/-- Normalize the two source types and parse their bodies together. This
makes convertible observations on opposite sides share the same column. -/
def recoverInterface (ha : HasKind d a .star) (hb : HasKind d b .star) :=
  readPair d (ConversionKeys.key ha).val (ConversionKeys.key hb).val

private theorem split_sound (w : TransportFamilyRead.Family d) (ok : splitFamily w = some z) :
    w.source = .all Finite.highKind (.arr (body z.inputs.get 0 z.domain) (body z.inputs.get 0 z.result)) := by
  obtain ⟨xs, hk, e⟩ := w
  cases e with
  | slot | all => contradiction
  | arr l r => cases ok; rfl

private theorem readPair_sound (hit : readPair d a b = some z) :
    a = scheme z.inputs.get z.domain ∧ b = scheme z.inputs.get z.result := by
  cases a with
  | all k a =>
    cases b with
    | all j b =>
      simp only [readPair] at hit
      split at hit
      next => contradiction
      next ok =>
        have ids : k = Finite.highKind ∧ j = Finite.highKind := by simpa using ok
        obtain ⟨rfl, rfl⟩ := ids
        obtain ⟨w, hw, hs⟩ := Option.bind_eq_some_iff.mp hit
        have eq := (TransportFamilyRead.read_sound hw).trans (split_sound w hs)
        have parts := Ty.arr.inj (Ty.all.inj eq).2
        exact ⟨congrArg (Ty.all _) parts.1, congrArg (Ty.all _) parts.2⟩
    | var | abs | arr | app => contradiction
  | var | abs | arr | app => contradiction

theorem recover_sound (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hit : recoverInterface ha hb = some z) :
    Conv a (scheme z.inputs.get z.domain) ∧ Conv b (scheme z.inputs.get z.result) := by
  obtain ⟨i, o⟩ := readPair_sound hit
  exact ⟨i ▸ (ConversionKeys.key ha).property.2, o ▸ (ConversionKeys.key hb).property.2⟩

/-- The joint reader accepts exactly pairs of source schemes with a common
finite list of external unary inputs, up to constructor β-conversion. The
list may be reordered, contain repeats, or include unused columns. -/
theorem recover_iff (ha : HasKind d a .star) (hb : HasKind d b .star) :
    (recoverInterface ha hb).isSome = true ↔
      ∃ z : Interface d, Conv a (scheme z.inputs.get z.domain) ∧
        Conv b (scheme z.inputs.get z.result) := by
  constructor
  · intro accepted
    obtain ⟨z, ok⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨z, recover_sound ha hb ok⟩
  · rintro ⟨z, ca, cb⟩
    let la := LocalTrace.unAll (scheme_kind z.kind z.domain)
    let lb := LocalTrace.unAll (scheme_kind z.kind z.result)
    have ka := (ConversionKeys.key_eq_iff ha (HasKind.all la)).mpr ca
    have kb := (ConversionKeys.key_eq_iff hb (HasKind.all lb)).mpr cb
    rw [key_all la] at ka
    rw [key_all lb] at kb
    let both := HasKind.all (HasKind.arr la lb)
    let family : TransportFamilyRead.Family d := ⟨z.inputs, z.kind, .arr z.domain z.result⟩
    have ok : (TransportFamilyRead.recover both).isSome = true :=
      (TransportFamilyRead.recover_iff both).mpr ⟨family, .refl⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ok
    change TransportFamilyRead.read d (ConversionKeys.key (HasKind.all (HasKind.arr la lb))).val = some w at hw
    rw [key_all (HasKind.arr la lb), key_arr la lb] at hw
    have shape := (Ty.all.inj (TransportFamilyRead.read_sound hw)).2
    unfold recoverInterface
    rw [ka, kb]
    simp only [readPair, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hw]
    obtain ⟨xs, hxs, pat⟩ := w
    cases pat with
    | slot | all => contradiction
    | arr => rfl

/-- Convert the source conclusion back to the two types given to the reader. -/
theorem source_from_read (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hit : recoverInterface ha hb = some z) (ok : checkBody z.domain z.result m = true) :
    HasType d [] (.lam m) (.arr a b) := by
  have eq := recover_sound ha hb hit
  exact .conv (source_carrier z.kind _ _ _ ok) (.arr eq.1.sym eq.2.sym) (.arr ha hb)

end FrontierResearch.Lowering.PointwiseSource
