import FrontierResearch.Lowering.OperationExpressions

/-! A proper type compiles to a finite expression with `n` proper arguments.
Each recursive call visits a strictly smaller extracted child.  The operation
name is the actual canonical syntax, not a quotient by its denotation.
-/
namespace FrontierResearch.Lowering.RecursiveCuts

open Problem5 Problem5.Omega CanonicalCuts CanonicalCutSubstitution
  OperationExpressions FiniteClients

abbrev formalContext (n : Nat) (ctx : List Kind) :=
  List.replicate n Kind.star ++ ctx

private def formalIndex (n : Nat) : Ty → Option (Fin n)
  | .var i => if h : i < n then some ⟨i, h⟩ else none
  | _ => none

private theorem prefixSub_tail (xs : List Ty) (i : Nat) :
    prefixSub xs (xs.length + i) = .var i := by
  induction xs generalizing i with
  | nil => simp [prefixSub]
  | cons x xs ih => simpa [prefixSub, Nat.succ_add] using ih i

private theorem properArguments (ctx : List Kind) (n : Nat) (a : Fin n → Ty)
    (ha : ∀ i, HasKind ctx (a i) .star) :
    DomainHeads.Arguments ctx (List.replicate n .star) (List.ofFn a) := by
  induction n with
  | zero => simpa using (DomainHeads.Arguments.nil (d := ctx))
  | succ n ih =>
      have head : HasKind ctx (a (0 : Fin (n + 1))) .star := ha _
      have tail :
          DomainHeads.Arguments ctx (List.replicate n .star)
            (List.ofFn (fun i : Fin n => a i.succ)) :=
        ih (a := fun i : Fin n => a i.succ) (fun i => ha i.succ)
      simpa only [List.replicate_succ, List.ofFn_succ] using
        (DomainHeads.Arguments.cons head tail)

private theorem prefix_valid (ctx : List Kind) (n : Nat) (a : Fin n → Ty)
    (ha : ∀ i, HasKind ctx (a i) .star) :
    LocalSubstitution.Valid (formalContext n ctx) ctx
      (prefixSub (List.ofFn a)) := by
  exact SimultaneousInputs.valid (properArguments ctx n a ha)

private theorem reindex_id (op : Operation) :
    reindex (fun i => i) op = op := by
  induction op <;> simp [reindex, *]

def compile (ctx : List Kind) (n : Nat) (t : Ty)
    (ht : HasKind (formalContext n ctx) t .star) : Code n 0 :=
  match formalIndex n t with
  | some i => .arg i
  | none =>
    let p := extract [] (formalContext n ctx) t
    node (reindex (fun i => i - n) p.operation)
      (p.children.attach.map (fun (u : {x // x ∈ p.children}) =>
        compile ctx n u.val
          (children_kind (locals := []) (ctx := formalContext n ctx)
            ht u.val u.property)))
termination_by treeSize t
decreasing_by
  exact children_smaller (locals := []) (ctx := formalContext n ctx)
    ht u.val u.property

private theorem index_zero (t : Ty) : formalIndex 0 t = none := by
  cases t <;> simp [formalIndex]

theorem compile_ground_node (ctx : List Kind) (t : Ty)
    (ht : HasKind ctx t .star) :
    compile ctx 0 t ht = node (extract [] ctx t).operation
      ((extract [] ctx t).children.attach.map
        (fun (u : {x // x ∈ (extract [] ctx t).children}) =>
          compile ctx 0 u.val
            (children_kind (locals := []) (ctx := ctx) (t := t)
              ht u.val u.property))) := by
  rw [compile, index_zero]
  simp only [Nat.sub_zero, reindex_id]
  simp [formalContext]

private theorem rigid (a : Fin n → Ty) {i k}
    (look : (formalContext n ctx)[i]? = some k) (ne : k ≠ .star) :
    prefixSub (List.ofFn a) i = .var (i - n) := by
  by_cases h : i < n
  · have eq : k = .star := by
      simpa [formalContext, List.getElem?_append, h] using look.symm
    exact (ne eq).elim
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    simpa using prefixSub_tail (List.ofFn a) j

private theorem root (a : Fin n → Ty) (t : Ty)
    (absent : formalIndex n t = none) (i : Nat)
    (eq : t = .var (0 + i)) :
    prefixSub (List.ofFn a) i = .var (i - n) := by
  subst t
  by_cases h : i < n
  · simp [formalIndex, h] at absent
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    simpa using prefixSub_tail (List.ofFn a) j

private theorem attached_map {xs : List α} {ys : List β} (s : α → β)
    (eq : ys = xs.map s) (f : {y // y ∈ ys} → γ)
    (g : {x // x ∈ xs} → γ)
    (point : ∀ x (hx : x ∈ xs),
      f ⟨s x, eq ▸ List.mem_map_of_mem hx⟩ = g ⟨x, hx⟩) :
    ys.attach.map f = xs.attach.map g := by
  subst ys
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have ix : i < xs.length := by simpa using hj
    simpa only [List.getElem_map, List.getElem_attach] using
      point xs[i] (List.getElem_mem (h := ix))

theorem compile_subst (ctx : List Kind) (n : Nat) (t : Ty)
    (kt : HasKind (formalContext n ctx) t .star) (a : Fin n → Ty)
    (ha : ∀ i, HasKind ctx (a i) .star)
    (kt' : HasKind ctx (t.subst (prefixSub (List.ofFn a))) .star) :
    compile ctx 0 (t.subst (prefixSub (List.ofFn a))) kt' =
      (compile ctx n t kt).bind
        (fun i => compile ctx 0 (a i) (ha i)) := by
  cases h : formalIndex n t with
  | some i =>
      have eq : t = .var i.val := by
        cases t with
        | var x =>
          simp only [formalIndex] at h
          split at h <;> cases h
          rfl
        | arr | all | app | abs => cases h
      subst t
      rw [compile.eq_def ctx n _ _, h]
      change compile ctx 0 (prefixSub (List.ofFn a) i.val) _ =
        compile ctx 0 (a i) _
      congr 1
      exact ProducersSyntax.first_prefix a i
  | none =>
      let s := prefixSub (List.ofFn a)
      let d := formalContext n ctx
      let p := extract [] d t
      let out := extract [] ctx (t.subst s)
      have nat : out = transport (fun i => i - n) s p :=
        CanonicalCutSubstitution.natural (flag := false) (locals := []) kt
          (prefix_valid ctx n a ha)
          (fun lk ne => rigid a lk ne) (Or.inr (root a t h))
      have sameOp : out.operation = reindex (fun i => i - n) p.operation :=
        congrArg Plan.operation nat
      have sameXs : out.children = p.children.map (Ty.subst s) :=
        congrArg Plan.children nat
      rw [compile_ground_node, compile.eq_def ctx n _ _, h, node_bind]
      simp only [List.map_map]
      refine (congrArg (fun op => node op _) sameOp).trans ?_
      apply congrArg (node _)
      apply attached_map (Ty.subst s) sameXs
      intro x hx
      exact compile_subst ctx n x
        (children_kind (locals := []) (ctx := d) kt x hx) a ha _
termination_by treeSize t
decreasing_by
  exact children_smaller (locals := []) (ctx := formalContext n ctx) kt x hx

end FrontierResearch.Lowering.RecursiveCuts
