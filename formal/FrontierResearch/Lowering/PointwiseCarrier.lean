import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.SchemeIntro

/-!
# Target declarations inferred from a checked pointwise body

The selector construction gives a function one declaration that can be
instantiated with a different first-order projection at each call.  This file
adds the missing target-side step for a fixed raw implementation.  The body is
checked while all selector variables are open.  Closing those variables then
gives the same raw lambda term a carrierScheme declaration.

The checker is deliberately exposed as a hypothesis.  It is executable and
its soundness is proved by SchemeIntro.checkAt_sound; the theorem therefore
does not assume a target typing of the lambda itself.
-/
namespace FrontierResearch
namespace Lowering
namespace PointwiseCarrier

open Problem5 Problem5.Omega
open ConversionCore
open GenericInterfaceSelectors
open Finite (SlotExpr)
open FiniteClients LocalColumns

private abbrev selectorKind (n : Nat) : Kind := arrows n .star

private theorem selector_var_kind {xs : List Ty} (n : Nat) (d : List Kind)
    (i : Fin xs.length) :
    F1.HasKind (List.replicate xs.length (selectorKind n) ++ d)
      (.var i.val) (selectorKind n) := by
  apply F1.HasKind.var
  simp [selectorKind, List.getElem?_append, i.isLt]

private theorem input_kind {xs : List Ty} (n : Nat) (input : SlotExpr xs)
    (d : List Kind) :
    F1.HasKind (List.replicate xs.length (selectorKind n) ++ d)
      (argumentScheme n (fun i : Fin xs.length => .var i.val) input) .star := by
  apply argument_kind
  intro i
  exact selector_var_kind n d i

private theorem close_selectors [F1.FirstKind q] (k : Nat)
    (h : F1.HasType (List.replicate k q ++ d) [] m t) :
    F1.HasType d [] m (bindKinds q k t) := by
  induction k generalizing t with
  | zero =>
      simpa [bindKinds] using h
  | succ k ih =>
      apply ih
      apply F1.HasType.gen
      simpa only [List.replicate_succ, List.cons_append, List.map_nil] using h

private abbrev F1Valid (d e : List Kind) (s : Nat → Ty) :=
  ∀ {i j}, d[i]? = some j → F1.HasKind e (s i) j

private theorem lift_valid {q : Kind} [F1.FirstKind q] {d e : List Kind} {s : Nat → Ty}
    (hs : F1Valid d e s) : F1Valid (q :: d) (q :: e) (liftSub s) := by
  intro i j hi
  cases i with
  | zero =>
      have eq : q = j := Option.some.inj hi
      subst j
      exact .var rfl
  | succ i =>
      exact F1.Boundary.kind_rename (hs hi) (fun {_ _} h => h)

private theorem kind_subst {d e : List Kind} {s : Nat → Ty}
    (h : F1.HasKind d t k) (hs : F1Valid d e s) :
    F1.HasKind e (t.subst s) k :=
  F1.Boundary.kind_subst h (fun {_ _} hi _ => hs hi)

private theorem conv_subst {d e : List Kind} {s : Nat → Ty}
    {a b : Ty} (h : F1.Conv d .star a b)
    (hs : F1Valid d e s) :
    F1.Conv e .star (a.subst s) (b.subst s) := by
  have ka := kind_subst (F1.conv_wellKinded h).1 hs
  have kb := kind_subst (F1.conv_wellKinded h).2 hs
  exact ConversionReflection.reflect_conv ka kb
    (Rigid.raw_sub (F1.Embedding.conv_embed h) s)

private theorem shift_kind (h : F1.HasKind d t k) (q : Kind) :
    F1.HasKind (q :: d) (t.rename Nat.succ) k :=
  F1.Boundary.kind_rename h (fun {_ _} hi => by simpa using hi)

private theorem shift_kind_under (h : F1.HasKind (r :: d) t k) (q : Kind) :
    F1.HasKind (r :: q :: d) (t.rename (upRen Nat.succ)) k :=
  F1.Boundary.kind_rename h (fun {i k} hi => by
    cases i with
    | zero => exact hi
    | succ i => simpa [upRen] using hi)

private inductive Entry (d : List Kind) : Ty → Ty → Prop where
  | same (a : Ty) : Entry d a a
  | inst {actual : Ty} {q : Kind} {b v : Ty} [F1.FirstKind q]
      (h : Entry d actual (.all q b))
      (hb : F1.HasKind (q :: d) b .star) (hv : F1.HasKind d v q) :
      Entry d actual (instantiate b v)

private theorem Entry.use (h : Entry d actual wanted)
    (look : g[i]? = some actual) (hk : F1.HasKind d wanted .star) :
    F1.HasType d g (.var i) wanted := by
  induction h with
  | same => exact .var look hk
  | @inst _ _ _ _ h hb hv ih =>
      exact .inst (ih (.all hb)) hv

private theorem Entry.shift (h : Entry d actual wanted) (q : Kind) :
    Entry (q :: d) (actual.rename Nat.succ) (wanted.rename Nat.succ) := by
  induction h with
  | same => exact .same _
  | @inst _ _ _ _ h hb hv ih =>
      rw [instRename]
      exact .inst ih (shift_kind_under hb q) (shift_kind hv q)

private theorem instantiate_fresh (b : Ty) :
    instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
  unfold instantiate
  rw [tySR]
  refine Eq.trans ?_ (tyIdentity b)
  apply congrArg (fun s => b.subst s)
  funext i
  cases i <;> rfl

/-- Open a closed type at fresh proper variables, while recording the
corresponding variable-use certificate.  This avoids any assumption that the
ambient kind context is first-order: each fresh coordinate is introduced by
the ordinary F₁ `gen`/`inst` interface itself. -/
private theorem open_fresh (n : Nat)
    (h : Entry d actual (Finite.closeSlots n b))
    (hb : F1.HasKind (List.replicate n .star ++ d) b .star) :
    Entry (List.replicate n .star ++ d) (renameDepth n actual) b := by
  induction n generalizing d actual b with
  | zero =>
      simpa [Finite.closeSlots, renameDepth] using h
  | succ n ih =>
      have hAll : F1.HasKind (List.replicate n .star ++ d)
          (.all .star b) .star := by
        apply F1.HasKind.all
        simpa only [List.replicate_succ, List.cons_append] using hb
      have opened := ih h hAll
      have shifted := Entry.shift opened .star
      have hbBody := shift_kind_under hb .star
      have hv0 : F1.HasKind (Kind.star :: (List.replicate n .star ++ d))
          (.var 0) .star := .var rfl
      have result := Entry.inst shifted hbBody hv0
      rw [instantiate_fresh] at result
      simpa only [renameDepth, List.replicate_succ, List.cons_append] using result

private theorem filled_kind_at {xs : List Ty} (d : List Kind)
    (s : Fin xs.length → Ty) (depth : Nat) (e : SlotExpr xs)
    (hs : ∀ i : Fin xs.length,
      F1.HasKind d (renameDepth depth (atIndex s i.val)) .star) :
    F1.HasKind d (fill (atIndex s) depth e) .star := by
  induction e generalizing d depth with
  | slot i =>
      simpa [fill] using hs i
  | arr a b ia ib =>
      exact .arr (ia (d := d) (depth := depth) hs)
        (ib (d := d) (depth := depth) hs)
  | all b ib =>
      apply F1.HasKind.all
      apply ib (d := .star :: d) (depth := depth + 1)
      intro i
      have hi := hs i
      simpa [renameDepth, Nat.add_assoc] using shift_kind hi .star

private theorem coordinate_value_kind (n m : Nat) (d : List Kind) (i : Fin m) :
    F1.HasKind
      (List.replicate n .star ++ List.replicate m (selectorKind n) ++ d)
      (applyVector (.var (n + i.val)) (fun j : Fin n => .var j.val)) .star := by
  apply apply_kind (args := List.ofFn (fun j : Fin n => .var j.val)) (k := .star)
  · apply F1.HasKind.var
    simp [List.getElem?_append, i.isLt]
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    apply F1.HasKind.var
    simp [List.getElem?_append, j.isLt]

private theorem renameDepth_var (n i : Nat) :
    renameDepth n (.var i) = .var (n + i) := by
  induction n with
  | zero => simp [renameDepth]
  | succ n ih =>
      simp [renameDepth, Ty.rename, ih, Nat.succ_add]

private theorem generalize_coordinates (n : Nat)
    (h : F1.HasType (List.replicate n .star ++ d)
      (g.map (fun t => renameDepth n t)) m t) :
    F1.HasType d g m (Finite.closeSlots n t) := by
  induction n generalizing d g t with
  | zero =>
      simpa [Finite.closeSlots, renameDepth] using h
  | succ n ih =>
      apply ih (d := d) (g := g) (t := .all .star t)
      apply F1.HasType.gen
      change F1.HasType (List.replicate (n + 1) .star ++ d)
        ((g.map (fun u => renameDepth n u)).map (Ty.rename Nat.succ)) m t
      simpa [List.map_map, Function.comp_def, renameDepth,
        List.replicate_succ, List.cons_append] using h

/-- The one independent-slot check used by the pointwise theorem. -/
def independentCheck {xs : List Ty} (input output : SlotExpr xs)
    (body : Term) : Bool :=
  SchemeIntro.checkAt (List.replicate xs.length .star)
    [input.first xs 0] body (output.first xs 0)

private theorem fill_atIndex_congr {xs : List Ty}
    (l r : Fin xs.length → Ty) (depth : Nat) (e : SlotExpr xs)
    (h : ∀ i, l i = r i) :
    fill (atIndex l) depth e = fill (atIndex r) depth e := by
  induction e generalizing depth with
  | slot i =>
      simp [fill, atIndex_eq, h i]
  | arr a b ia ib =>
      simp [fill, ia, ib]
  | all b ib =>
      simp [fill, ib]

private theorem argument_close_body {xs : List Ty} (n : Nat)
    (e : SlotExpr xs) :
    argumentScheme n (fun i : Fin xs.length => .var i.val) e =
      Finite.closeSlots n
        (fill (atIndex (fun i : Fin xs.length =>
          applyVector (.var (n + i.val)) (fun j : Fin n => .var j.val))) 0 e) := by
  unfold argumentScheme
  apply congrArg (Finite.closeSlots n)
  apply fill_atIndex_congr
  intro i
  rw [renameDepth_var]
  congr 1

private abbrev Entries (e : List Kind) (g G : List Ty) (s : Nat → Ty) :=
  ∀ {i : Nat} {a : Ty}, g[i]? = some a →
    ∃ t, G[i]? = some t ∧ Entry e t (a.subst s)

/-- F₁ typing is stable under a well-kinded constructor substitution when
each source term declaration has a target declaration whose variable can be
used at the substituted type.  The raw term is unchanged. -/
private theorem transport (h : F1.HasType d g m a) {s : Nat → Ty}
    (hs : F1Valid d e s) (env : Entries e g G s) :
    F1.HasType e G m (a.subst s) := by
  revert e s G
  induction h with
  | var look hk =>
      intro e G s hs env
      obtain ⟨_, ht, hp⟩ := env look
      exact hp.use ht (kind_subst hk hs)
  | lam hk hbody ih =>
      intro e G s hs env
      apply F1.HasType.lam (kind_subst hk hs)
      apply ih hs
      intro i a look
      cases i with
      | zero =>
          cases look
          exact ⟨_, rfl, Entry.same _⟩
      | succ i =>
          obtain ⟨t, ht, hp⟩ := env (by simpa [List.getElem?_cons] using look)
          refine ⟨t, ?_, ?_⟩
          · simpa [List.getElem?_cons] using ht
          · exact hp
  | app hf hu ihF ihU =>
      intro e G s hs env
      exact .app (ihF hs env) (ihU hs env)
  | @gen q d g m b _ h ih =>
      intro e G s hs env
      apply F1.HasType.gen
      apply ih (lift_valid hs)
      intro i t ht
      rw [List.getElem?_map] at ht
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨u, hu, hp⟩ := env ha
      refine ⟨u.rename Nat.succ, Finite.map_getElem? _ hu, ?_⟩
      have shifted := hp.shift q
      have eq : (a.rename Nat.succ).subst (liftSub s) =
          (a.subst s).rename Nat.succ := by
        rw [tySR, tyRS]
        rfl
      rw [eq]
      exact shifted
  | inst ht hv ih =>
      intro e G s hs env
      rw [ConversionCore.instSub]
      exact .inst (ih hs env) (kind_subst hv hs)
  | conv ht cv hk ih =>
      intro e G s hs env
      exact .conv (ih hs env) (conv_subst cv hs) (kind_subst hk hs)

private theorem generalized_body
    {xs : List Ty} (n : Nat) (input output : SlotExpr xs)
    (body : Term) (d : List Kind)
    (h : independentCheck input output body = true) :
    F1.HasType
      (List.replicate xs.length (selectorKind n) ++ d)
      [argumentScheme n (fun i : Fin xs.length => .var i.val) input]
      body
      (argumentScheme n (fun i : Fin xs.length => .var i.val) output) := by
  let coords : Fin n → Ty := fun i => .var i.val
  let vals : Fin xs.length → Ty := fun i =>
    applyVector (.var (n + i.val)) coords
  let e : List Kind := List.replicate xs.length (selectorKind n) ++ d
  let big : List Kind := List.replicate n .star ++ e
  let inBody : Ty := fill (atIndex vals) 0 input
  let outBody : Ty := fill (atIndex vals) 0 output
  have hvals : ∀ i, F1.HasKind big (vals i) .star := by
    intro i
    dsimp [big, e, vals, coords]
    simpa [List.append_assoc] using coordinate_value_kind n xs.length d i
  have hsub : F1Valid (List.replicate xs.length .star) big (atIndex vals) := by
    intro i k hi
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt : i < xs.length := by simpa using bound
    have hstar : k = .star := by
      simpa [List.getElem?_replicate, hlt] using hi.symm
    rw [hstar, atIndex_eq vals ⟨i, hlt⟩]
    simpa [big, e, List.append_assoc] using hvals ⟨i, hlt⟩
  have hin : F1.HasKind big inBody .star := by
    dsimp [inBody]
    apply filled_kind_at big vals 0 input
    intro i
    simpa [renameDepth, atIndex_eq] using hvals i
  have hsource : F1.HasType (List.replicate xs.length .star)
      [input.first xs 0] body (output.first xs 0) :=
    SchemeIntro.checkAt_sound h
  have firstIn : (input.first xs 0).subst (atIndex vals) = inBody := by
    dsimp [inBody]
    simpa [liftSubN] using first_subst_fill_at input (atIndex vals) 0
  have firstOut : (output.first xs 0).subst (atIndex vals) = outBody := by
    dsimp [outBody]
    simpa [liftSubN] using first_subst_fill_at output (atIndex vals) 0
  have argIn := argument_close_body n input
  have argOut := argument_close_body n output
  have entryIn : Entry e
      (argumentScheme n (fun i : Fin xs.length => .var i.val) input)
      (Finite.closeSlots n inBody) := by
    rw [argIn]
    exact .same _
  have openedIn : Entry big
      (renameDepth n (argumentScheme n (fun i : Fin xs.length => .var i.val) input))
      inBody := by
    apply open_fresh n entryIn
    simpa [big, e] using hin
  have transported : F1.HasType big
      [renameDepth n (argumentScheme n (fun i : Fin xs.length => .var i.val) input)]
      body outBody := by
    have ht := transport hsource hsub (G :=
      [renameDepth n (argumentScheme n (fun i : Fin xs.length => .var i.val) input)])
      (fun {i} {a} look => by
        cases i with
        | zero =>
            cases look
            refine ⟨_, rfl, ?_⟩
            rw [firstIn]
            exact openedIn
        | succ i => simp at look)
    rw [firstOut] at ht
    exact ht
  have closed := generalize_coordinates (d := e)
    (g := [argumentScheme n (fun i : Fin xs.length => .var i.val) input]) n (by
      simpa [big, e] using transported)
  simpa [Finite.closeSlots, e, argOut, outBody, vals, coords] using closed

/-- A single independent-slot check proves the actual selector carrier
declaration for every coordinate width.  The raw lambda body is unchanged;
only the declaration used for its free argument is transported and then
generalized over the fresh proper coordinates. -/
theorem from_slots {xs : List Ty} (n : Nat)
    (input output : SlotExpr xs) (body : Term) (d : List Kind)
    (h : independentCheck input output body = true) :
    F1.HasType d [] (.lam body) (carrierScheme n input output) := by
  have hb := generalized_body n input output body d h
  have hl : F1.HasType
      (List.replicate xs.length (selectorKind n) ++ d) []
      (.lam body)
      (.arr
        (argumentScheme n (fun i : Fin xs.length => .var i.val) input)
        (argumentScheme n (fun i : Fin xs.length => .var i.val) output)) :=
    .lam (input_kind n input d) hb
  have closed := close_selectors xs.length hl
  simpa [carrierScheme, bindKinds, selectorKind] using closed

end PointwiseCarrier
end Lowering
end FrontierResearch
