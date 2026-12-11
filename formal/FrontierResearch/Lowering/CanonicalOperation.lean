import FrontierResearch.Lowering.CanonicalCuts
import FrontierResearch.Lowering.ShellOperation

/-! The canonical-cut operation and the scoped-shell operation are the same
syntax with different hole indexing.  This adapter labels holes in preorder,
so the first child is hole 0, the next child is hole 1, and so on. -/
namespace FrontierResearch.Lowering.CanonicalOperation

open Problem5 Problem5.Omega
open CanonicalCuts
open ScopedShells
open FiniteClients

/-! Reindex every hole while preserving all scoped constructors. -/

def Shell.mapHoles (f : Fin n → Fin m) : Shell n → Shell m
  | .hole i => .hole (f i)
  | .bound i => .bound i
  | .outer i => .outer i
  | .arr a b => .arr (mapHoles f a) (mapHoles f b)
  | .all k a => .all k (mapHoles f a)
  | .abs k a => .abs k (mapHoles f a)
  | .app a b => .app (mapHoles f a) (mapHoles f b)

private def leftHoles (a b : CanonicalCuts.Operation) :
    Fin a.arity → Fin (CanonicalCuts.Operation.arity (.arr a b)) :=
  fun i => ⟨i.val, by simp [CanonicalCuts.Operation.arity] <;> omega⟩

private def rightHoles (a b : CanonicalCuts.Operation) :
    Fin b.arity → Fin (CanonicalCuts.Operation.arity (.arr a b)) :=
  fun i => ⟨a.arity + i.val, by simp [CanonicalCuts.Operation.arity] <;> omega⟩

private def leftHolesApp (a b : CanonicalCuts.Operation) :
    Fin a.arity → Fin (CanonicalCuts.Operation.arity (.app a b)) :=
  fun i => ⟨i.val, by simp [CanonicalCuts.Operation.arity] <;> omega⟩

private def rightHolesApp (a b : CanonicalCuts.Operation) :
    Fin b.arity → Fin (CanonicalCuts.Operation.arity (.app a b)) :=
  fun i => ⟨a.arity + i.val, by simp [CanonicalCuts.Operation.arity] <;> omega⟩

/-! The recursive branch maps the right child past all holes of the left
child.  The resulting shell has exactly the operation's preorder arity. -/

def ofOperation : (o : CanonicalCuts.Operation) → Shell o.arity
  | .hole => .hole ⟨0, by decide⟩
  | .bound i => .bound i
  | .outer i => .outer i
  | .arr a b =>
      .arr (Shell.mapHoles (leftHoles a b) (ofOperation a))
        (Shell.mapHoles (rightHoles a b) (ofOperation b))
  | .app a b =>
      .app (Shell.mapHoles (leftHolesApp a b) (ofOperation a))
        (Shell.mapHoles (rightHolesApp a b) (ofOperation b))
  | .all k a => .all k (ofOperation a)
  | .abs k a => .abs k (ofOperation a)

private theorem mapHoles_run (f : Fin n → Fin m) (s : Shell n)
    (depth : Nat) (holes : Fin m → Ty) :
    (Shell.mapHoles f s).run depth holes =
      s.run depth (fun i => holes (f i)) := by
  induction s generalizing depth with
  | hole => rfl
  | bound => rfl
  | outer => rfl
  | arr _ _ il ir => simp only [Shell.mapHoles, Shell.run, il, ir]
  | all _ _ ih => simp only [Shell.mapHoles, Shell.run, ih]
  | abs _ _ ih => simp only [Shell.mapHoles, Shell.run, ih]
  | app _ _ il ir => simp only [Shell.mapHoles, Shell.run, il, ir]

private def valueAt (xs : List Ty) (h : xs.length = n) (i : Fin n) : Ty :=
  xs.get ⟨i.val, by rw [h]; exact i.isLt⟩

private theorem valueAt_take {xs : List Ty} {m q : Nat}
    (h : xs.length = m + q)
    (i : Fin m) :
    valueAt (xs.take m) (by rw [List.length_take, h, Nat.min_eq_left (by omega)]) i =
      valueAt xs h ⟨i.val, by omega⟩ := by
  change (xs.take m).get _ = xs.get _
  exact List.getElem_take

private theorem valueAt_drop {xs : List Ty} {m n : Nat}
    (h : xs.length = m + n) (i : Fin n) :
    valueAt (xs.drop m) (by rw [List.length_drop, h]; omega) i =
      valueAt xs h ⟨m + i.val, by omega⟩ := by
  change (xs.drop m).get _ = xs.get _
  exact List.getElem_drop

private theorem operation_run_agree
    (o : CanonicalCuts.Operation) (depth : Nat) (xs : List Ty)
    (h : xs.length = o.arity) :
    CanonicalCuts.Operation.run o depth xs =
      (ofOperation o).run depth (fun i => valueAt xs h i) := by
  induction o generalizing depth xs with
  | hole =>
      cases xs with
      | nil => simp [CanonicalCuts.Operation.arity] at h
      | cons x xs =>
          have h' : xs.length + 1 = 1 := by
            simpa [CanonicalCuts.Operation.arity, List.length_cons] using h
          have hxlen : xs.length = 0 := by omega
          have hx : xs = [] := List.eq_nil_of_length_eq_zero hxlen
          subst xs
          rfl
  | bound i => rfl
  | outer i => rfl
  | arr a b ia ib =>
      change xs.length = a.arity + b.arity at h
      have hleft : (xs.take a.arity).length = a.arity := by
        rw [List.length_take, Nat.min_eq_left]
        omega
      have hright : (xs.drop a.arity).length = b.arity := by
        rw [List.length_drop, h]
        omega
      simp only [CanonicalCuts.Operation.run, ofOperation, Shell.run]
      rw [ia depth (xs.take a.arity) hleft,
        ib depth (xs.drop a.arity) hright]
      rw [mapHoles_run, mapHoles_run]
      have leftVec :
          (fun i => valueAt (xs.take a.arity) hleft i) =
            (fun i => valueAt xs h (leftHoles a b i)) := by
        funext i
        change (xs.take a.arity).get _ = xs.get _
        exact List.getElem_take
      have rightVec :
          (fun i => valueAt (xs.drop a.arity) hright i) =
            (fun i => valueAt xs h (rightHoles a b i)) := by
        funext i
        change (xs.drop a.arity).get _ = xs.get _
        exact List.getElem_drop
      rw [leftVec, rightVec]
      rfl
  | app a b ia ib =>
      change xs.length = a.arity + b.arity at h
      have hleft : (xs.take a.arity).length = a.arity := by
        rw [List.length_take, Nat.min_eq_left]
        omega
      have hright : (xs.drop a.arity).length = b.arity := by
        rw [List.length_drop, h]
        omega
      simp only [CanonicalCuts.Operation.run, ofOperation, Shell.run]
      rw [ia depth (xs.take a.arity) hleft,
        ib depth (xs.drop a.arity) hright]
      rw [mapHoles_run, mapHoles_run]
      have leftVec :
          (fun i => valueAt (xs.take a.arity) hleft i) =
            (fun i => valueAt xs h (leftHolesApp a b i)) := by
        funext i
        change (xs.take a.arity).get _ = xs.get _
        exact List.getElem_take
      have rightVec :
          (fun i => valueAt (xs.drop a.arity) hright i) =
            (fun i => valueAt xs h (rightHolesApp a b i)) := by
        funext i
        change (xs.drop a.arity).get _ = xs.get _
        exact List.getElem_drop
      rw [leftVec, rightVec]
      rfl
  | all k a ih =>
      simp only [CanonicalCuts.Operation.run, ofOperation, Shell.run]
      exact congrArg (Ty.all k) (ih (depth := depth + 1) (xs := xs) h)
  | abs k a ih =>
      simp only [CanonicalCuts.Operation.run, ofOperation, Shell.run]
      exact congrArg (Ty.abs k) (ih (depth := depth + 1) (xs := xs) h)

/-! A complete canonical plan supplies exactly one child for each preorder
hole.  Its list run therefore agrees with the indexed scoped-shell run. -/

def planHoles (p : CanonicalCuts.Plan) :
    Fin p.operation.arity → Ty :=
  fun i => valueAt p.children p.complete i

theorem Plan.run_agree (p : CanonicalCuts.Plan) (depth : Nat) :
    p.run depth =
      (ofOperation p.operation).run depth (planHoles p) := by
  exact operation_run_agree p.operation depth p.children p.complete

end FrontierResearch.Lowering.CanonicalOperation
