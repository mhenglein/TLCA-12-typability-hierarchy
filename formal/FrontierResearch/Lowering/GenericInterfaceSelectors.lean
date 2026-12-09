import FrontierResearch.Lowering.TransportBoundaryMap

/-! A finite family of equalities among outputs can be chosen at a call
to a shared function. The witnesses are first-order type constructors:
each is a projection of a tuple of proper types. The same projections
work at every row, even when the rows have different kind contexts. -/
namespace FrontierResearch.Lowering.GenericInterfaceSelectors

open Problem5 Problem5.Omega ConversionCore ConversionNormal FiniteClients LocalColumns
open Finite (SlotExpr)

/-- All arguments have kind ★. The result may already be curried. -/
def arrows : Nat → Kind → Kind
  | 0, k => k
  | n+1, k => arrows n (.arr .star k)

instance arrowsFirst (n : Nat) (k : Kind) [F1.FirstKind k] : F1.FirstKind (arrows n k) := by
  induction n generalizing k with
  | zero => exact (inferInstance : F1.FirstKind k)
  | succ n ih => exact ih (.arr .star k)

def abstractArgs : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => abstractArgs n (.abs .star t)

/-- Slot zero is the innermost binder, so its argument is applied last. -/
def applyArgs (f : Ty) : List Ty → Ty
  | [] => f
  | a :: more => .app (applyArgs f more) a

theorem abstract_kind [F1.FirstKind k] (h : F1.HasKind (List.replicate n .star ++ d) t k) :
    F1.HasKind d (abstractArgs n t) (arrows n k) := by
  induction n generalizing t k with
  | zero => exact h
  | succ n ih =>
    apply ih (k := .arr .star k)
    apply F1.HasKind.abs
    simpa only [List.replicate_succ, List.cons_append] using h

theorem apply_kind [F1.FirstKind k] {args : List Ty} (hf : F1.HasKind d f (arrows args.length k))
    (h : ∀ a ∈ args, F1.HasKind d a .star) : F1.HasKind d (applyArgs f args) k := by
  induction args generalizing k with
  | nil => exact hf
  | cons a as ih => exact .app (ih (k := .arr .star k) hf (fun t ht => h t (.tail _ ht))) (h a (.head _))

theorem apply_abstract (args : List Ty) (t : Ty) :
    Conv (applyArgs (abstractArgs args.length t) args) (t.subst (prefixSub args)) := by
  induction args generalizing t with
  | nil => exact (tyIdentity t).symm ▸ (Conv.refl (a := t))
  | cons a as ih =>
    apply (Conv.app (ih (.abs .star t)) .refl).trans
    rw [← instantiate_prefix]
    exact .beta

def projection (i : Fin n) := abstractArgs n (.var i.val)

theorem projection_kind (i : Fin n) : F1.HasKind d (projection i) (arrows n .star) := by
  apply abstract_kind
  apply F1.HasKind.var
  simp [List.getElem?_append, i.isLt]

def applyVector (f : Ty) (v : Fin n → Ty) := applyArgs f (List.ofFn v)

theorem selects_raw (i : Fin n) (v : Fin n → Ty) :
    Conv (applyVector (projection i) v) (v i) := by
  have eq := apply_abstract (List.ofFn v) (.var i.val)
  rw [List.length_ofFn] at eq
  change Conv (applyArgs (abstractArgs n (.var i.val)) (List.ofFn v)) (atIndex v i.val) at eq
  rwa [atIndex_eq] at eq

theorem selects (i : Fin n) (v : Fin n → Ty) (h : ∀ j, F1.HasKind d (v j) .star) :
    F1.Conv d .star (applyVector (projection i) v) (v i) := by
  refine ConversionReflection.reflect_conv ?_ (h i) ?_
  · apply apply_kind (args := List.ofFn v) (k := .star) (by simpa using (projection_kind (d := d) i))
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact h j
  · exact selects_raw i v

private def representative (part : Fin m → Fin n) (b : Fin n) :=
  (List.finRange m).find? (fun i => decide (part i = b))

private theorem representative_hit (part : Fin m → Fin n) (i : Fin m) :
    ∃ j, representative part (part i) = some j ∧ part j = part i := by
  have existsHit : (representative part (part i)).isSome = true :=
    List.find?_isSome.mpr ⟨i,List.mem_finRange _,decide_eq_true rfl⟩
  obtain ⟨j,h⟩ := Option.isSome_iff_exists.mp existsHit
  exact ⟨j,h,of_decide_eq_true (List.find?_some (p := fun j => decide (part j = part i)) h)⟩

/-- An unused position receives the closed polymorphic identity type. -/
def rowValues (part : Fin m → Fin n) (a : Fin m → Ty) (j : Fin n) : Ty :=
  ((representative part j).map a).getD Rigid.unitTy

theorem row_kind (part : Fin m → Fin n) (h : ∀ i, F1.HasKind d (a i) .star) (j : Fin n) :
    F1.HasKind d (rowValues part a j) .star := by
  unfold rowValues
  cases representative part j with
  | none => exact .all (.arr (.var rfl) (.var rfl))
  | some i => exact h i

/-- The table has an arbitrary row type R. There is a single fixed projection
per original column. Coincident columns must agree up to F₁ β-conversion at
every row. This condition is also sufficient. Zero columns and unused group
indices are allowed. The construction uses the first member of each group. -/
theorem table_iff {R : Type} (d : R → List Kind) (part : Fin m → Fin n) (a : R → Fin m → Ty)
    (h : ∀ s i, F1.HasKind (d s) (a s i) .star) :
    (∃ v : R → Fin n → Ty, (∀ s j, F1.HasKind (d s) (v s j) .star) ∧
      ∀ s i, F1.Conv (d s) .star (applyVector (projection (part i)) (v s)) (a s i)) ↔
    ∀ s i j, part i = part j → F1.Conv (d s) .star (a s i) (a s j) := by
  constructor
  · rintro ⟨v,_,hv⟩ s i j eq
    exact (hv s i).sym.trans (eq ▸ hv s j)
  · intro same
    refine ⟨fun s => rowValues part (a s), fun s => row_kind part (h s), ?_⟩
    intro s i
    have use := selects (part i) _ (row_kind part (h s))
    obtain ⟨j,mem,eq⟩ := representative_hit part i
    have val : rowValues part (a s) (part i) = a s j := by
      unfold rowValues
      rw [mem]
      rfl
    exact use.trans (val ▸ same s j i eq)

private theorem lift_conv (c : F1.Conv d .star a b) (n : Nat) :
    F1.Conv (under d n) .star (renameDepth n a) (renameDepth n b) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    obtain ⟨ka,kb⟩ := F1.conv_wellKinded ih
    exact ConversionReflection.reflect_conv (Inhabitation.kind_rename_succ ka)
      (Inhabitation.kind_rename_succ kb) (convRename (F1.Embedding.conv_embed ih) Nat.succ)

/-- Conversion of the leaves extends to the entire pattern, including arrow
domains and occurrences below fresh proper-type variables. -/
theorem fill_congr {xs : List Ty} {l r : Fin xs.length → Ty}
    (h : ∀ i, F1.Conv d .star (l i) (r i)) (e : SlotExpr xs) (n : Nat) :
    F1.Conv (under d n) .star (fill (atIndex l) n e) (fill (atIndex r) n e) := by
  induction e generalizing n with
  | slot i => simpa only [fill, atIndex_eq] using lift_conv (h i) n
  | arr _ _ il ir => exact .arr (il n) (ir n)
  | all _ ih => exact .all (ih (n+1))

private theorem apply_sub (f : Ty) (args : List Ty) (s : Nat → Ty) :
    (applyArgs f args).subst s = applyArgs (f.subst s) (args.map (Ty.subst s)) := by
  induction args with
  | nil => rfl
  | cons a as ih => exact congrArg (fun t => Ty.app t (a.subst s)) ih

private theorem fill_sub {xs : List Ty} (e : SlotExpr xs) (l : Fin xs.length → Ty)
    (i : Nat) (s : Nat → Ty) :
    (fill (atIndex l) i e).subst (liftSubN i s) =
      fill (atIndex (fun j => (l j).subst s)) i e := by
  induction e generalizing i with
  | slot j => simp only [fill, atIndex_eq, ProducersSyntax.shift_lift]
  | arr _ _ il ir => simp only [fill, Ty.subst, il, ir]
  | all _ ih => exact congrArg (Ty.all .star) (ih (i+1))

private def coords (n : Nat) := fun i : Fin n => Ty.var i.val

/-- The argument declaration seen by the function. First-order constructor
variables in sel stay outside the n universally bound proper coordinates. -/
def argumentScheme {xs : List Ty} (n : Nat) (sel : Fin xs.length → Ty) (e : SlotExpr xs) :=
  Finite.closeSlots n (fill (atIndex (fun i => applyVector (renameDepth n (sel i)) (coords n))) 0 e)

theorem argument_sub (sel : Fin xs.length → Ty) (e : SlotExpr xs) (n : Nat) (s : Nat → Ty) :
    (argumentScheme n sel e).subst s = argumentScheme n (fun i => (sel i).subst s) e := by
  rw [argumentScheme, ProducersSyntax.telescope_sub, argumentScheme]
  apply congrArg (Finite.closeSlots n)
  refine (fill_sub e (fun i => applyVector (renameDepth n (sel i)) (coords n)) 0 (liftSubN n s)).trans ?_
  apply congrArg (fun rows => fill (atIndex rows) 0 e)
  funext i
  simp only [applyVector, apply_sub, ProducersSyntax.shift_lift, List.map_ofFn]
  congr 2
  funext j
  exact ProducersSyntax.lift_local s j.isLt

private theorem close_conv (h : F1.Conv (List.replicate n .star ++ d) .star a b) :
    F1.Conv d .star (Finite.closeSlots n a) (Finite.closeSlots n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (.all (by simpa only [List.replicate_succ, List.cons_append] using h))

/-- After replacing the selectors with projections, the full argument type is
convertible to the scheme with precisely that column map. Conversion works
in either direction, even in the domain of a function. -/
theorem selected_scheme {xs ys : List Ty} (part : Fin xs.length → Fin ys.length) (e : SlotExpr xs) :
    F1.Conv d .star (argumentScheme ys.length (fun i => projection (part i)) e)
      (lowScheme ys (TransportBoundaryMap.relabel part e)) := by
  let n := ys.length
  let D := List.replicate n Kind.star ++ d
  have hk (i : Fin n) : F1.HasKind D (coords n i) .star := by
    apply F1.HasKind.var
    simp [D, List.getElem?_append, i.isLt]
  have h (i : Fin xs.length) : F1.Conv D .star
      (applyVector (renameDepth n (projection (part i))) (coords n)) (.var (part i).val) := by
    rw [closed_renameDepth (Shared.closed_sub (projection_kind (d := []) (part i))) n]
    exact selects (part i) _ hk
  apply close_conv
  exact (TransportBoundaryMap.fill_vars part e 0) ▸ fill_congr h e 0

private def bindKinds (q : Kind) : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => bindKinds q n (.all q t)

private theorem instKinds (xs : List Ty) (t : Ty) (hk : ∀ x ∈ xs, F1.HasKind d x q)
    (h : F1.HasType d g m (bindKinds q xs.length t)) :
    F1.HasType d g m (t.subst (prefixSub xs)) := by
  induction xs generalizing t with
  | nil => simpa [prefixSub, tyIdentity, bindKinds] using h
  | cons x xs ih =>
    have outer := ih (.all q t) (fun a ha => hk a (.tail x ha)) h
    exact (instantiate_prefix t x xs) ▸ F1.HasType.inst outer (hk x (.head xs))

/-- One closed prefix of selector variables is shared by all uses of f.
The result type lives in its original ambient kind context. -/
def consumerScheme {xs : List Ty} (n : Nat) (e : SlotExpr xs) (result : Ty) :=
  bindKinds (arrows n .star) xs.length (.arr (argumentScheme n (fun i => .var i.val) e)
    (renameDepth xs.length result))

/-- A single f can accept any partition with the chosen coordinate width.
The only target-type hypotheses are its declaration and that of its supplied
argument. The raw application f p is identical for all partitions. -/
theorem apply_consumer {xs ys : List Ty} (e : SlotExpr xs) (part : Fin xs.length → Fin ys.length)
    (hf : F1.HasType d g f (consumerScheme ys.length e result))
    (hp : F1.HasType d g p (lowScheme ys (TransportBoundaryMap.relabel part e))) :
    F1.HasType d g (.app f p) result := by
  let sels := fun i : Fin xs.length => projection (part i)
  let vals := List.ofFn sels
  let body := Ty.arr (argumentScheme ys.length (fun i : Fin xs.length => .var i.val) e) (renameDepth xs.length result)
  have len : vals.length = xs.length := List.length_ofFn
  have hf' : F1.HasType d g f (bindKinds (arrows ys.length .star) vals.length body) := len.symm ▸ hf
  have use := instKinds vals body (q := arrows ys.length .star) (fun x hx => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact projection_kind (part i)) hf'
  change F1.HasType d g f (.arr ((argumentScheme _ _ e).subst (prefixSub vals))
    ((renameDepth xs.length result).subst (prefixSub vals))) at use
  have out_eq : (renameDepth xs.length result).subst (prefixSub vals) = result := by
    rw [← len, ProducersSyntax.undo_prefix]
  rw [argument_sub, out_eq] at use
  have same : (fun i : Fin xs.length => (Ty.var i.val).subst (prefixSub vals)) = sels := by
    funext i
    exact atIndex_eq sels i
  rw [same] at use
  have c := selected_scheme (d := d) part e
  exact .app use (.conv hp c.sym (F1.conv_wellKinded c).1)

private theorem relabel_comp {xs ys zs : List Ty} (p : Fin xs.length → Fin ys.length)
    (r : Fin ys.length → Fin zs.length) (e : SlotExpr xs) :
    TransportBoundaryMap.relabel r (TransportBoundaryMap.relabel p e) =
      TransportBoundaryMap.relabel (fun i => r (p i)) e := by
  induction e with
  | slot i => rfl
  | arr x y ix iy => simp only [TransportBoundaryMap.relabel, ix, iy]
  | all b ih => exact congrArg Finite.SlotExpr.all ih

/-- Different calls may start with different numbers of argument columns.
They use the same function declaration at a common width. An injection pads
an argument; an arbitrary coordinate map may also identify more columns. -/
theorem apply_padded_consumer {xs ys zs : List Ty} (e : SlotExpr xs)
    (part : Fin xs.length → Fin ys.length) (coord : Fin ys.length → Fin zs.length)
    (hf : F1.HasType d g f (consumerScheme zs.length e result))
    (hp : F1.HasType d g p (lowScheme ys (TransportBoundaryMap.relabel part e))) :
    F1.HasType d g (.app f p) result := by
  have padded := TransportBoundaryMap.reindex _ coord hp
  rw [relabel_comp] at padded
  exact apply_consumer e _ hf padded

private theorem lift_kind_in (q : Kind) (h : F1.HasKind d a k) (n : Nat) :
    F1.HasKind (List.replicate n q ++ d) (renameDepth n a) k := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, renameDepth] using
      (Inhabitation.kind_rename_succ (q := q) ih)

theorem argument_kind {xs : List Ty} {sel : Fin xs.length → Ty} (e : SlotExpr xs) (n : Nat)
    (h : ∀ i, F1.HasKind d (sel i) (arrows n .star)) :
    F1.HasKind d (argumentScheme n sel e) .star := by
  apply closeSlots_kind
  let kctx := List.replicate n Kind.star ++ d
  have kh (i : Fin xs.length) :
      F1.HasKind kctx (applyVector (renameDepth n (sel i)) (coords n)) .star := by
    apply apply_kind (k := .star) (args := List.ofFn (coords n))
      (by simpa using lift_kind_in .star (h i) n)
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    apply F1.HasKind.var
    simp [kctx, List.getElem?_append, j.isLt]
  exact (F1.conv_wellKinded (fill_congr (fun i => F1.Conv.refl (kh i)) e 0)).1

private theorem bind_kind [F1.FirstKind q] (h : F1.HasKind (List.replicate n q ++ d) t .star) :
    F1.HasKind d (bindKinds q n t) .star := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact ih (.all (by simpa only [List.replicate_succ, List.cons_append] using h))

theorem consumer_kind {xs : List Ty} (n : Nat) (e : SlotExpr xs) (hr : F1.HasKind d r .star) :
    F1.HasKind d (consumerScheme n e r) .star := by
  apply bind_kind
  apply F1.HasKind.arr _ (lift_kind_in _ hr xs.length)
  apply argument_kind
  intro i
  apply F1.HasKind.var
  simp [List.getElem?_append, i.isLt]

/-- One choice of selectors can occur on both sides of an arrow. -/
def carrierScheme {xs : List Ty} (n : Nat) (input output : SlotExpr xs) :=
  let atVars := argumentScheme n (fun i : Fin xs.length => .var i.val)
  bindKinds (arrows n .star) xs.length (.arr (atVars input) (atVars output))

private theorem subst_argument {xs ys : List Ty} (e : SlotExpr xs) (part : Fin xs.length → Fin ys.length) :
    (argumentScheme ys.length (fun i : Fin xs.length => .var i.val) e).subst
      (atIndex (fun i => projection (part i))) = argumentScheme ys.length (fun i => projection (part i)) e := by
  rw [argument_sub]
  apply congrArg (fun sels => argumentScheme ys.length sels e)
  funext i
  exact atIndex_eq _ i

/-- Each call may select a different partition; within that call its function
domain and result use the same partition. Both slot patterns are arbitrary. -/
theorem apply_carrier {xs ys : List Ty} (input output : SlotExpr xs) (part : Fin xs.length → Fin ys.length)
    (hf : F1.HasType d g f (carrierScheme ys.length input output))
    (hp : F1.HasType d g p (lowScheme ys (TransportBoundaryMap.relabel part input))) :
    F1.HasType d g (.app f p) (lowScheme ys (TransportBoundaryMap.relabel part output)) := by
  let sels := fun i : Fin xs.length => projection (part i)
  let body := Ty.arr (argumentScheme ys.length (fun i : Fin xs.length => .var i.val) input)
    (argumentScheme ys.length (fun i : Fin xs.length => .var i.val) output)
  have use := instKinds (d := d) (g := g) (m := f) (List.ofFn sels) body (q := arrows ys.length .star) (fun x hx => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact projection_kind (part i)) (by simpa [body, carrierScheme] using hf)
  change F1.HasType d g f (.arr ((argumentScheme _ _ input).subst (atIndex sels))
    ((argumentScheme _ _ output).subst (atIndex sels))) at use
  rw [subst_argument input part, subst_argument output part] at use
  have ci := selected_scheme (d := d) part input
  have co := selected_scheme (d := d) part output
  exact .conv (.app use (.conv hp ci.sym (F1.conv_wellKinded ci).1)) co (F1.conv_wellKinded co).2

private theorem generalize_selectors [F1.FirstKind q] (k : Nat)
    (h : F1.HasType (List.replicate k q ++ d) [] m t) : F1.HasType d [] m (bindKinds q k t) := by
  induction k generalizing t with
  | zero => exact h
  | succ n ih =>
    apply ih
    apply F1.HasType.gen
    simpa only [List.map_nil, List.replicate_succ, List.cons_append] using h

/-- The quantified declaration is inhabited for every pattern, including
when some of its specialized argument types themselves have no inhabitant. -/
theorem carrier_identity {xs : List Ty} (n : Nat) (e : SlotExpr xs) :
    F1.HasType d [] Term.identity (carrierScheme n e e) := by
  apply generalize_selectors
  have hk : F1.HasKind (List.replicate xs.length (arrows n .star) ++ d)
      (argumentScheme n (fun i : Fin xs.length => .var i.val) e) .star := by
    apply argument_kind
    intro i
    apply F1.HasKind.var
    simp [List.getElem?_append, i.isLt]
  exact .lam hk (.var rfl hk)

end FrontierResearch.Lowering.GenericInterfaceSelectors
