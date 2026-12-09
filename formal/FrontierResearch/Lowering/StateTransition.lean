import FrontierResearch.Lowering.GenericInterfaceSelectors

/-! A binary operation on finitely many Church selectors. The two
applications choose a row and a column. Both choices are ordinary β-steps. -/
namespace FrontierResearch.Lowering.StateTransition

open Problem5 Problem5.Omega GenericInterfaceSelectors FiniteClients

abbrev stateKind (n : Nat) : Kind := arrows n .star

theorem abstract_sub (n : Nat) (b : Ty) (s : Nat → Ty) :
    (abstractArgs n b).subst s = abstractArgs n (b.subst (liftSubN n s)) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (.abs .star b)

private theorem list_sub (f : Ty) (args : List Ty) (s : Nat → Ty) :
    (applyArgs f args).subst s = applyArgs (f.subst s) (args.map (Ty.subst s)) := by
  induction args with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun z => Ty.app z (x.subst s)) ih

theorem vector_sub (f : Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (applyVector f v).subst s = applyVector (f.subst s) (fun i => (v i).subst s) := by
  simp only [applyVector, list_sub, List.map_ofFn, Function.comp_def]

theorem abstract_conv (n : Nat) (h : Conv x y) : Conv (abstractArgs n x) (abstractArgs n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih (Conv.abs h)

theorem abstract_kind_omega {n : Nat} (h : HasKind (List.replicate n .star ++ d) b k) :
    HasKind d (abstractArgs n b) (arrows n k) := by
  induction n generalizing b k with
  | zero => exact h
  | succ n ih => exact ih (k := .arr .star k) (.abs (by simpa only [List.replicate_succ, List.cons_append] using h))

private theorem list_kind {as : List Ty} (hf : HasKind d f (arrows as.length k))
    (hk : ∀ t ∈ as, HasKind d t .star) : HasKind d (applyArgs f as) k := by
  induction as generalizing k with
  | nil => exact hf
  | cons a as ih => exact .app (ih (k := .arr .star k) hf (fun t ht => hk t (.tail _ ht))) (hk a (.head _))

theorem vector_kind (hf : HasKind d f (arrows n k)) {v : Fin n → Ty}
    (hk : ∀ i, HasKind d (v i) .star) : HasKind d (applyVector f v) k := by
  apply list_kind (by simpa using hf)
  intro t ht
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
  exact hk i

theorem lift_kind (hf : HasKind d f k) (n : Nat) :
    HasKind (List.replicate n .star ++ d) (renameDepth n f) k := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    apply ProducersSyntax.omega_rename ih
    intro i j look
    simpa only [List.replicate_succ, List.cons_append, List.getElem?_cons_succ] using look

/-- Open compilation. The extra n binders name the possible answer types.
Outer terms l and r are the two unknown selectors. -/
def compile (op : Fin n → Fin n → Fin n) (l r : Ty) : Ty :=
  abstractArgs n (applyVector (renameDepth n l) (fun i =>
    applyVector (renameDepth n r) (fun j => .var (op i j).val)))

theorem compile_sub (op : Fin n → Fin n → Fin n) (l r : Ty) (s : Nat → Ty) :
    (compile op l r).subst s = compile op (l.subst s) (r.subst s) := by
  simp only [compile, abstract_sub, vector_sub, ProducersSyntax.shift_lift, Ty.subst,
    ProducersSyntax.lift_local s (op _ _).isLt]

def stateOp (n : Nat) (op : Fin n → Fin n → Fin n) : Ty :=
  .abs (stateKind n) (.abs (stateKind n) (compile op (.var 1) (.var 0)))

theorem stateOp_kind (n : Nat) (op : Fin n → Fin n → Fin n) :
    HasKind [] (stateOp n op) (.arr (stateKind n) (.arr (stateKind n) (stateKind n))) := by
  apply HasKind.abs
  apply HasKind.abs
  apply abstract_kind_omega
  exact vector_kind (lift_kind (HasKind.var (by rfl) (d := [stateKind n, stateKind n]) (i := 1)) n)
    (fun i => vector_kind (lift_kind (HasKind.var (by rfl) (d := [stateKind n, stateKind n]) (i := 0)) n)
      (fun j => HasKind.var (by simp [List.getElem?_append, (op i j).isLt])))

theorem drop_rename (x y : Ty) : (x.rename Nat.succ).subst (oneSub y) = x := by
  rw [ConversionCore.tySR]
  exact ConversionCore.tyIdentity x

theorem stateOp_at (n : Nat) (op : Fin n → Fin n → Fin n) (i j : Fin n) :
    Conv (.app (.app (stateOp n op) (projection i)) (projection j)) (projection (op i j)) := by
  apply (Conv.app Conv.beta Conv.refl).trans
  apply Conv.beta.trans
  change Conv (((compile op (.var 1) (.var 0)).subst (liftSub (oneSub (projection i)))).subst
    (oneSub (projection j))) _
  rw [compile_sub, compile_sub]
  change Conv (compile op (((projection i).rename Nat.succ).subst (oneSub (projection j))) (projection j)) _
  rw [drop_rename]
  unfold compile
  rw [closed_renameDepth (Shared.closed_sub (projection_kind (d := []) i)),
      closed_renameDepth (Shared.closed_sub (projection_kind (d := []) j))]
  exact abstract_conv n ((selects_raw i _).trans (selects_raw j _))

end FrontierResearch.Lowering.StateTransition
