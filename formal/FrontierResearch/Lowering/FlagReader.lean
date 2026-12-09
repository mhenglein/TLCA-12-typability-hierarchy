import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.FiniteClassifier

/-! A representation answers two kinds of query. A Church boolean selects
the ordinary type or one of a finite list of supplied answers. Both answers
are proper types, so the representation has order two at every width. -/
namespace FrontierResearch.Lowering.FlagReader

open Problem5 Problem5.Omega GenericInterfaceSelectors FiniteClients
open StateTransition (stateKind vector_sub vector_kind abstract_kind_omega)
open ProofAlgebra

abbrev flagKind : Kind := .arr .star (.arr .star .star)
abbrev carrier (n : Nat) : Kind := .arr flagKind (stateKind n)
private def yes : Ty := .abs .star (.abs .star (.var 1))
private def no : Ty := .abs .star (.abs .star (.var 0))
private def choose (q a b : Ty) : Ty := .app (.app q a) b
private def run (x q : Ty) (v : Fin n → Ty) : Ty := applyVector (.app x q) v
private def value (n : Nat) (x : Ty) := run x yes (fun _ : Fin n => Rigid.unitTy)
def view (n : Nat) : Ty := .abs (carrier n) (value n (.var 0))

private theorem choose_yes (a b : Ty) : Conv (choose yes a b) a := by
  apply (Conv.app Conv.beta Conv.refl).trans
  apply Conv.beta.trans
  change Conv ((a.rename Nat.succ).subst (oneSub b)) a
  rw [StateTransition.drop_rename]
  exact .refl

private theorem choose_no (a b : Ty) : Conv (choose no a b) b :=
  (Conv.app Conv.beta Conv.refl).trans Conv.beta

private theorem run_sub (x q : Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (run x q v).subst s = run (x.subst s) (q.subst s) (fun i => (v i).subst s) :=
  vector_sub _ _ _

private theorem value_sub (n : Nat) (x : Ty) (s : Nat → Ty) :
    (value n x).subst s = value n (x.subst s) := run_sub ..

private theorem view_at (n : Nat) (x : Ty) : Conv (.app (view n) x) (value n x) := by
  apply Conv.beta.trans
  change Conv ((value n (.var 0)).subst (oneSub x)) _
  rw [value_sub]
  exact .refl

private theorem run_kind {v : Fin n → Ty} (hx : HasKind d x (carrier n)) (hq : HasKind d q flagKind)
    (hv : ∀ i, HasKind d (v i) .star) : HasKind d (run x q v) .star := vector_kind (.app hx hq) hv
private theorem yes_kind (d : List Kind) : HasKind d yes flagKind := .abs (.abs (.var rfl))
private theorem no_kind (d : List Kind) : HasKind d no flagKind := .abs (.abs (.var rfl))
private theorem unit_kind (d : List Kind) : HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
private theorem value_kind {n} (h : HasKind d x (carrier n)) : HasKind d (value n x) .star :=
  run_kind h (yes_kind _) (fun _ => unit_kind _)

private def node (op : Fin n → Fin n → Fin n) (x y q : Ty) (v : Fin n → Ty) : Ty :=
  choose q (.arr (value n x) (value n y))
    (run x no (fun i => run y no (fun j => v (op i j))))

private def atom (i : Fin n) (x q : Ty) (v : Fin n → Ty) : Ty := choose q x (v i)
private def slots (i : Fin n) := Ty.var i.val

def arrow (n : Nat) (op : Fin n → Fin n → Fin n) : Ty :=
  .abs (carrier n) (.abs (carrier n) (.abs flagKind
    (abstractArgs n (node op (.var (n+2)) (.var (n+1)) (.var n) slots))))

def box (n : Nat) (i : Fin n) : Ty :=
  .abs .star (.abs flagKind (abstractArgs n (atom i (.var (n+1)) (.var n) slots)))

private theorem node_sub (op : Fin n → Fin n → Fin n) (x y q : Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (node op x y q v).subst s = node op (x.subst s) (y.subst s) (q.subst s) (fun i => (v i).subst s) := by
  simp only [node, choose, Ty.subst, value_sub, run_sub]
  rfl

private theorem proper_slots (tail : List Kind) (i : Fin n) :
    HasKind (List.replicate n .star ++ tail) (slots i) .star :=
  .var (by simp [List.getElem?_append, i.isLt])

private theorem arrow_kind (n : Nat) (op : Fin n → Fin n → Fin n) :
    HasKind [] (arrow n op) (.arr (carrier n) (.arr (carrier n) (carrier n))) := by
  apply HasKind.abs; apply HasKind.abs; apply HasKind.abs; apply abstract_kind_omega
  let d := List.replicate n Kind.star ++ [flagKind, carrier n, carrier n]
  have q : HasKind d (.var n) flagKind := .var (by simp [d])
  have l : HasKind d (.var (n+2)) (carrier n) := .var (by simp [d])
  have r : HasKind d (.var (n+1)) (carrier n) := .var (by simp [d])
  exact .app (.app q (.arr (value_kind l) (value_kind r)))
    (run_kind l (no_kind _) (fun i => run_kind r (no_kind _) (fun j => proper_slots _ (op i j))))

private theorem box_kind (n : Nat) (i : Fin n) : HasKind [] (box n i) (.arr .star (carrier n)) := by
  apply HasKind.abs; apply HasKind.abs; apply abstract_kind_omega
  let d := List.replicate n Kind.star ++ [flagKind, Kind.star]
  have q : HasKind d (.var n) flagKind := .var (by simp [d])
  have x : HasKind d (.var (n+1)) .star := .var (by simp [d])
  exact .app (.app q x) (proper_slots _ i)

private def binds : List Kind → Ty → Ty
  | [], b => b
  | k :: ks, b => binds ks (.abs k b)

private theorem binds_append (ks rest : List Kind) (b : Ty) :
    binds (ks ++ rest) b = binds rest (binds ks b) := by
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih => exact ih (.abs k b)

private theorem binds_proper (n : Nat) (b : Ty) : binds (List.replicate n .star) b = abstractArgs n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, binds, abstractArgs] using ih (.abs .star b)

private theorem many_beta (ks : List Kind) (as : List Ty) (b : Ty) (len : ks.length = as.length) :
    Conv (applyArgs (binds ks b) as) (b.subst (prefixSub as)) := by
  induction as generalizing ks b with
  | nil =>
    have empty := List.length_eq_zero_iff.mp len
    subst ks
    exact (ConversionCore.tyIdentity b).symm ▸ Conv.refl
  | cons a as ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      apply (Conv.app (ih ks (.abs k b) (Nat.succ.inj len)) Conv.refl).trans
      rw [← instantiate_prefix]
      exact .beta

private theorem apply_append (as rest : List Ty) (f : Ty) :
    applyArgs f (as ++ rest) = applyArgs (applyArgs f rest) as := by
  induction as with
  | nil => rfl
  | cons a as ih => exact congrArg (fun t => Ty.app t a) ih

private theorem from_tail (as rest : List Ty) (i : Nat) :
    prefixSub (as ++ rest) (as.length + i) = prefixSub rest i := by
  induction as with
  | nil => simp
  | cons a as ih => simpa only [List.cons_append, List.length_cons, Nat.succ_add, prefixSub] using ih

private theorem from_slots (v : Fin n → Ty) (rest : List Ty) (i : Fin n) :
    prefixSub (List.ofFn v ++ rest) i.val = v i := by
  have hi : i.val < (List.ofFn v ++ rest).length := by simp; omega
  have hit := prefixSub_map_get id (List.ofFn v ++ rest) ⟨i.val, hi⟩
  have bound : i.val < (List.ofFn v).length := by simp
  simpa [List.getElem_append_left (bs := rest) bound] using hit

private theorem tail_slots (v : Fin n → Ty) (rest : List Ty) (i : Nat) :
    prefixSub (List.ofFn v ++ rest) (n+i) = prefixSub rest i := by simpa using from_tail (List.ofFn v) rest i

private theorem run_arrow (op : Fin n → Fin n → Fin n) (x y q : Ty) (v : Fin n → Ty) :
    Conv (run (.app (.app (arrow n op) x) y) q v) (node op x y q v) := by
  let b := node op (.var (n+2)) (.var (n+1)) (.var n) slots
  let rest := [q,y,x]
  have cv := many_beta (List.replicate n .star ++ [flagKind,carrier n,carrier n]) (List.ofFn v ++ rest)
    b (by simp [rest])
  rw [binds_append, binds_proper, apply_append] at cv
  apply cv.trans
  dsimp only [b]
  have hq := tail_slots v rest 0
  simp only [Nat.add_zero] at hq
  rw [node_sub]
  simp only [Ty.subst, slots, from_slots, tail_slots, hq]
  exact .refl

private theorem run_box (i : Fin n) (x q : Ty) (v : Fin n → Ty) :
    Conv (run (.app (box n i) x) q v) (atom i x q v) := by
  let b := atom i (.var (n+1)) (.var n) slots
  let rest := [q,x]
  have cv := many_beta (List.replicate n .star ++ [flagKind,.star]) (List.ofFn v ++ rest) b (by simp [rest])
  rw [binds_append, binds_proper, apply_append] at cv
  apply cv.trans
  dsimp only [b, atom, choose, Ty.subst, slots]
  have hq := tail_slots v rest 0
  simp only [Nat.add_zero] at hq
  rw [hq, tail_slots, from_slots]
  exact .refl

def table (n : Nat) (leaf : Fin n) (op : Fin n → Fin n → Fin n) : Algebra where
  carrier := carrier n
  view := view n
  arrow := arrow n op
  box := box n leaf
  view_kind := .abs (value_kind (HasKind.var rfl))
  arrow_kind := arrow_kind n op
  box_kind := box_kind n leaf
  view_arrow x y := (view_at n _).trans ((run_arrow op x y yes _).trans
    ((choose_yes _ _).trans (.arr (view_at n x).sym (view_at n y).sym)))
  view_box x := (view_at n _).trans ((run_box leaf x yes _).trans (choose_yes _ _))

def seed (n : Nat) (i : Fin n) : Ty := .app (box n i) Rigid.unitTy

/-- A state is specified by what it returns on every possible list of
answers. This avoids any appeal to η-conversion or uniqueness of encodings. -/
def Carries (n : Nat) (x : Ty) (i : Fin n) := ∀ v, Conv (run x no v) (v i)

private theorem seed_kind (n : Nat) (i : Fin n) : HasKind [] (seed n i) (carrier n) :=
  .app (box_kind n i) (unit_kind [])

private theorem seed_at (i : Fin n) : Carries n (seed n i) i :=
  fun v => (run_box i _ no v).trans (choose_no _ _)

private theorem step_at (op : Fin n → Fin n → Fin n) (hx : Carries n x i) (hy : Carries n y j) :
    Carries n (.app (.app (arrow n op) x) y) (op i j) :=
  fun v => (run_arrow op x y no v).trans ((choose_no _ _).trans ((hx _).trans (hy _)))

private theorem list_conv (args : List Ty) (h : Conv f g) : Conv (applyArgs f args) (applyArgs g args) := by
  induction args with
  | nil => exact h
  | cons a as ih => exact .app ih .refl

def reader (n : Nat) (leaf : Fin n) (v : Fin n → Ty) : Ty :=
  .abs (.arr (carrier n) (carrier n)) (.app (box n leaf)
    (run (.app (.var 0) (seed n leaf)) no (fun i => (v i).rename Nat.succ)))

private theorem reader_kind (leaf : Fin n) (op : Fin n → Fin n → Fin n) {v : Fin n → Ty}
    (hv : ∀ i, HasKind d (v i) .star) :
    HasKind d (reader n leaf v) (lift (table n leaf op) Finite.highKind) := by
  apply HasKind.abs
  apply HasKind.app (ProducersSyntax.omega_closed (box_kind n leaf))
  exact run_kind (.app (HasKind.var rfl) (ProducersSyntax.omega_closed (seed_kind n leaf))) (no_kind _)
    (fun i => ProducersSyntax.omega_rename (hv i) (fun {_ _} look => by simpa using look))

private theorem reader_at (leaf : Fin n) (f : Ty) (v : Fin n → Ty) :
    Conv (.app (reader n leaf v) f) (.app (box n leaf) (run (.app f (seed n leaf)) no v)) := by
  apply Conv.beta.trans
  change Conv ((Ty.app _ _).subst (oneSub f)) _
  simp only [Ty.subst, Shared.closed_omega_sub (box_kind n leaf), run_sub,
    Shared.closed_omega_sub (seed_kind n leaf), StateTransition.drop_rename]
  exact .refl

def machine (n : Nat) (leaf : Fin n) (op : Fin n → Fin n → Fin n) : FiniteClassifier.Machine n leaf op where
  alg := table n leaf op
  seed := seed n leaf
  carries := Carries n
  start := seed_at leaf
  step := step_at op
  convert h hy v := (list_conv _ (Conv.app h Conv.refl)).trans (hy v)
  reader := reader n leaf
  kind_reader := reader_kind leaf op
  read v hf := (Conv.app Conv.refl (reader_at leaf _ v)).trans (((table n leaf op).view_box _).trans (hf v))

private theorem state_order (n : Nat) (k : Kind) :
    F1.Boundary.kindOrder (arrows n k) = if n = 0 then F1.Boundary.kindOrder k
      else max 1 (F1.Boundary.kindOrder k) := by
  induction n generalizing k with
  | zero => simp [arrows]
  | succ n ih =>
    rw [arrows, ih]
    simp [F1.Boundary.kindOrder]
    omega

/-- Translating a source kind adds exactly two to its order, independently
of the number and depth of the inputs. -/
theorem lift_order (n : Nat) (leaf : Fin n) (op : Fin n → Fin n → Fin n) (k : Kind) :
    F1.Boundary.kindOrder (lift (table n leaf op) k) = F1.Boundary.kindOrder k + 2 := by
  induction k with
  | star =>
    have bound : F1.Boundary.kindOrder (stateKind n) ≤ 1 := by
      rw [stateKind, state_order]
      split <;> decide
    change max 2 (F1.Boundary.kindOrder (stateKind n)) = 2
    omega
  | arr a b ha hb =>
    simp only [lift, F1.Boundary.kindOrder, ha, hb]
    omega

/-- The final observer stays at order four for every family size. -/
theorem reader_order (n : Nat) (leaf : Fin n) (op : Fin n → Fin n → Fin n) :
    F1.Boundary.kindOrder (lift (table n leaf op) Finite.highKind) = 4 :=
  lift_order n leaf op Finite.highKind

end FrontierResearch.Lowering.FlagReader
