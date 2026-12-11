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

private theorem ofFn_valueAt {xs : List Ty} {n : Nat} (h : xs.length = n) :
    List.ofFn (fun i : Fin n => valueAt xs h i) = xs := by
  subst n
  simp only [valueAt, List.get_eq_getElem]
  exact List.ofFn_getElem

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

private theorem mapHoles_scoped (f : Fin n → Fin m) {s : Shell n}
    (h : ScopedAt depth s) :
    ScopedAt depth (Shell.mapHoles f s) := by
  induction s generalizing depth with
  | hole => trivial
  | bound i => exact h
  | outer i => trivial
  | arr _ _ il ir => exact ⟨il h.1, ir h.2⟩
  | all _ _ ih => exact ih h
  | abs _ _ ih => exact ih h
  | app _ _ il ir => exact ⟨il h.1, ir h.2⟩

private theorem extracted_scoped
    (cut : Bool) (locals ambient : List Kind) (t : Ty) :
    ScopedAt locals.length
      (ofOperation (CanonicalCuts.extractAt cut locals ambient t).operation) := by
  induction t generalizing locals cut with
  | var i =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.var i) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        simp [CanonicalCuts.Plan.cut, ofOperation, ScopedAt]
      · by_cases hl : i < locals.length
        · rw [CanonicalCuts.extractAt, if_neg hc, dif_pos hl]
          simp [CanonicalCuts.Plan.bound, ofOperation, ScopedAt, hl]
        · rw [CanonicalCuts.extractAt, if_neg hc, dif_neg hl]
          simp [CanonicalCuts.Plan.outer, ofOperation, ScopedAt]
  | arr a b ia ib =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.arr a b) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        simp [CanonicalCuts.Plan.cut, ofOperation, ScopedAt]
      · rw [CanonicalCuts.extractAt, if_neg hc]
        change ScopedAt locals.length
          (.arr (Shell.mapHoles (leftHoles _ _)
              (ofOperation (CanonicalCuts.extractAt true locals ambient a).operation))
            (Shell.mapHoles (rightHoles _ _)
              (ofOperation (CanonicalCuts.extractAt true locals ambient b).operation)))
        exact ⟨mapHoles_scoped (leftHoles _ _) (ia (cut := true) (locals := locals)),
          mapHoles_scoped (rightHoles _ _) (ib (cut := true) (locals := locals))⟩
  | app f a ihf iha =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.app f a) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        simp [CanonicalCuts.Plan.cut, ofOperation, ScopedAt]
      · rw [CanonicalCuts.extractAt, if_neg hc]
        change ScopedAt locals.length
          (.app (Shell.mapHoles (leftHolesApp _ _)
              (ofOperation (CanonicalCuts.extractAt true locals ambient f).operation))
            (Shell.mapHoles (rightHolesApp _ _)
              (ofOperation (CanonicalCuts.extractAt true locals ambient a).operation)))
        exact ⟨mapHoles_scoped (leftHolesApp _ _)
            (ihf (cut := true) (locals := locals)),
          mapHoles_scoped (rightHolesApp _ _)
            (iha (cut := true) (locals := locals))⟩
  | all k b ih =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.all k b) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        simp [CanonicalCuts.Plan.cut, ofOperation, ScopedAt]
      · rw [CanonicalCuts.extractAt, if_neg hc]
        change ScopedAt (locals.length + 1)
          (ofOperation (CanonicalCuts.extractAt true (k :: locals) ambient b).operation)
        exact ih (cut := true) (locals := k :: locals)
  | abs k b ih =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.abs k b) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        simp [CanonicalCuts.Plan.cut, ofOperation, ScopedAt]
      · rw [CanonicalCuts.extractAt, if_neg hc]
        change ScopedAt (locals.length + 1)
          (ofOperation (CanonicalCuts.extractAt true (k :: locals) ambient b).operation)
        exact ih (cut := true) (locals := k :: locals)

/-- The Fω meaning of a canonical operation.  Its `outer` slots are the
ambient de Bruijn variables; its proper children become the operation inputs.
-/
def meaning (op : CanonicalCuts.Operation) : Ty :=
  ShellOperation.operation (ofOperation op) (fun i => Ty.var i)

private theorem renameDepth_var (depth i : Nat) :
    FiniteClients.renameDepth depth (.var i) = .var (depth + i) := by
  induction depth with
  | zero => simp [FiniteClients.renameDepth]
  | succ depth ih =>
      simp [FiniteClients.renameDepth, ih, Ty.rename, Nat.succ_add]

private theorem runWith_var (s : Shell n) (depth : Nat)
    (holes : Fin n → Ty) :
    s.runWith depth holes (fun i => Ty.var i) = s.run depth holes := by
  induction s generalizing depth with
  | hole => rfl
  | bound => rfl
  | outer i => simp [ScopedShells.Shell.runWith, ScopedShells.Shell.run,
      renameDepth_var, Nat.add_comm]
  | arr _ _ ihl ihr =>
      simp only [ScopedShells.Shell.runWith, ScopedShells.Shell.run, ihl, ihr]
  | all _ _ ih =>
      simp only [ScopedShells.Shell.runWith, ScopedShells.Shell.run, ih]
  | abs _ _ ih =>
      simp only [ScopedShells.Shell.runWith, ScopedShells.Shell.run, ih]
  | app _ _ ihf iha =>
      simp only [ScopedShells.Shell.runWith, ScopedShells.Shell.run, ihf, iha]

/-! A typed skeleton records the kind of every leaf without mentioning the
  concrete children.  The operation extractor gives every hole kind ★; all
  other leaves retain their source lookup. -/

private inductive OperationTyped (ambient : List Kind) :
    List Kind → CanonicalCuts.Operation → Kind → Prop where
  | hole {locals : List Kind} :
      OperationTyped ambient locals .hole .star
  | bound {locals : List Kind} {i : Nat} {k : Kind}
      (h : locals[i]? = some k) :
      OperationTyped ambient locals (.bound i) k
  | outer {locals : List Kind} {i : Nat} {k : Kind}
      (h : ambient[i]? = some k) :
      OperationTyped ambient locals (.outer i) k
  | arr {locals : List Kind} {a b : CanonicalCuts.Operation} :
      OperationTyped ambient locals a .star →
      OperationTyped ambient locals b .star →
      OperationTyped ambient locals (.arr a b) .star
  | app {locals : List Kind} {f a : CanonicalCuts.Operation}
      {j k : Kind} :
      OperationTyped ambient locals f (.arr j k) →
      OperationTyped ambient locals a j →
      OperationTyped ambient locals (.app f a) k
  | all {locals : List Kind} {q : Kind} {a : CanonicalCuts.Operation} :
      OperationTyped ambient (q :: locals) a .star →
      OperationTyped ambient locals (.all q a) .star
  | abs {locals : List Kind} {q j : Kind} {a : CanonicalCuts.Operation} :
      OperationTyped ambient (q :: locals) a j →
      OperationTyped ambient locals (.abs q a) (.arr q j)

private inductive ShellTyped (n : Nat) (ambient : List Kind) :
    List Kind → Shell n → Kind → Prop where
  | hole {locals : List Kind} {i : Fin n} :
      ShellTyped n ambient locals (.hole i) .star
  | bound {locals : List Kind} {i : Nat} {k : Kind}
      (h : locals[i]? = some k) :
      ShellTyped n ambient locals (.bound i) k
  | outer {locals : List Kind} {i : Nat} {k : Kind}
      (h : ambient[i]? = some k) :
      ShellTyped n ambient locals (.outer i) k
  | arr {locals : List Kind} {a b : Shell n} :
      ShellTyped n ambient locals a .star →
      ShellTyped n ambient locals b .star →
      ShellTyped n ambient locals (.arr a b) .star
  | app {locals : List Kind} {f a : Shell n} {j k : Kind} :
      ShellTyped n ambient locals f (.arr j k) →
      ShellTyped n ambient locals a j →
      ShellTyped n ambient locals (.app f a) k
  | all {locals : List Kind} {q : Kind} {a : Shell n} :
      ShellTyped n ambient (q :: locals) a .star →
      ShellTyped n ambient locals (.all q a) .star
  | abs {locals : List Kind} {q j : Kind} {a : Shell n} :
      ShellTyped n ambient (q :: locals) a j →
      ShellTyped n ambient locals (.abs q a) (.arr q j)

private theorem ShellTyped.mapHoles
    {m n : Nat} {ambient locals : List Kind} {s : Shell m} {k : Kind}
    (f : Fin m → Fin n)
    (h : ShellTyped m ambient locals s k) :
    ShellTyped n ambient locals (Shell.mapHoles f s) k := by
  induction h with
  | hole => exact ShellTyped.hole
  | bound h => exact ShellTyped.bound h
  | outer h => exact ShellTyped.outer h
  | arr hl hr ihl ihr => exact ShellTyped.arr ihl ihr
  | app hf ha ihf iha => exact ShellTyped.app ihf iha
  | all hb ih => exact ShellTyped.all ih
  | abs hb ih => exact ShellTyped.abs ih

private theorem lookup_append_left {xs ys : List Kind} {i : Nat} {k : Kind}
    (h : xs[i]? = some k) : (xs ++ ys)[i]? = some k := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private theorem lookup_append_right {xs ys : List Kind} {i : Nat} {k : Kind}
    (h : ys[i]? = some k) : (xs ++ ys)[xs.length + i]? = some k := by
  rw [List.getElem?_append_right (by omega)]
  simp [h]

private theorem lookup_replicate (n : Nat) (i : Fin n) :
    (List.replicate n Kind.star)[i.val]? = some Kind.star := by
  simp [i.isLt]

private theorem ShellTyped.realize
    {n : Nat} {ambient locals : List Kind} {s : Shell n} {k : Kind}
    (h : ShellTyped n ambient locals s k) :
    HasKind (locals ++ List.replicate n .star ++ ambient)
      (s.runWith locals.length (fun i => Ty.var i.val)
        (fun i => FiniteClients.renameDepth n (.var i))) k := by
  induction h with
  | @hole locals i =>
      simp only [ScopedShells.Shell.runWith, renameDepth_var]
      apply HasKind.var
      simpa only [List.append_assoc] using
        (lookup_append_right (xs := locals)
          (ys := List.replicate n Kind.star ++ ambient)
          (lookup_append_left (xs := List.replicate n Kind.star)
            (ys := ambient) (lookup_replicate n i)))
  | bound h =>
      simp only [ScopedShells.Shell.runWith]
      apply HasKind.var
      exact lookup_append_left (lookup_append_left h)
  | @outer locals i k h =>
      simp only [ScopedShells.Shell.runWith, renameDepth_var]
      apply HasKind.var
      simpa only [List.length_replicate, List.append_assoc, Nat.add_assoc] using
        (lookup_append_right (xs := locals)
          (ys := List.replicate n Kind.star ++ ambient)
          (lookup_append_right (xs := List.replicate n Kind.star)
            (ys := ambient) h))
  | arr hl hr ihl ihr =>
      simp only [ScopedShells.Shell.runWith]
      exact HasKind.arr ihl ihr
  | app hf ha ihf iha =>
      simp only [ScopedShells.Shell.runWith]
      exact HasKind.app ihf iha
  | all hb ih =>
      simp only [ScopedShells.Shell.runWith, List.cons_append]
      exact HasKind.all ih
  | abs hb ih =>
      simp only [ScopedShells.Shell.runWith, List.cons_append]
      exact HasKind.abs ih

private theorem ofOperation_typed
    {ambient locals : List Kind} {o : CanonicalCuts.Operation} {k : Kind}
    (h : OperationTyped ambient locals o k) :
    ShellTyped o.arity ambient locals (ofOperation o) k := by
  induction h with
  | hole => exact ShellTyped.hole
  | bound h => exact ShellTyped.bound h
  | outer h => exact ShellTyped.outer h
  | arr hl hr ihl ihr =>
      exact ShellTyped.arr
        (ShellTyped.mapHoles (leftHoles _ _) ihl)
        (ShellTyped.mapHoles (rightHoles _ _) ihr)
  | app hf ha ihf iha =>
      exact ShellTyped.app
        (ShellTyped.mapHoles (leftHolesApp _ _) ihf)
        (ShellTyped.mapHoles (rightHolesApp _ _) iha)
  | all hb ih => exact ShellTyped.all ih
  | abs hb ih => exact ShellTyped.abs ih

private theorem eligible_star_local
    {locals ambient : List Kind} {t : Ty} {k : Kind}
    (kt : HasKind (locals ++ ambient) t k)
    (h : ProperCut.eligible locals ambient t = true) :
    HasKind (locals ++ ambient) t .star := by
  simp only [ProperCut.eligible, Bool.and_eq_true, beq_iff_eq] at h
  exact ProducersReadback.infer_iff.mp h.1

private theorem eligible_kind_eq_star
    {locals ambient : List Kind} {t : Ty} {k : Kind}
    (kt : HasKind (locals ++ ambient) t k)
    (h : ProperCut.eligible locals ambient t = true) :
    k = .star := by
  simp only [ProperCut.eligible, Bool.and_eq_true, beq_iff_eq] at h
  have hk := ProducersReadback.infer_iff.mpr kt
  exact Option.some.inj (hk.symm.trans h.1)

private theorem extractAt_typed
    (cut : Bool) {locals ambient : List Kind} {t : Ty} {k : Kind}
    (kt : HasKind (locals ++ ambient) t k) :
    OperationTyped ambient locals
      (CanonicalCuts.extractAt cut locals ambient t).operation k := by
  induction t generalizing locals cut k with
  | var i =>
      by_cases hc : cut = true ∧ ProperCut.eligible locals ambient (.var i) = true
      · rw [CanonicalCuts.extractAt, if_pos hc]
        have hk := eligible_kind_eq_star kt hc.2
        subst k
        exact OperationTyped.hole
      · by_cases hl : i < locals.length
        · rw [CanonicalCuts.extractAt, if_neg hc, dif_pos hl]
          cases kt with
          | var h =>
              exact OperationTyped.bound (by
                simpa [List.getElem?_append, hl] using h)
        · rw [CanonicalCuts.extractAt, if_neg hc, dif_neg hl]
          cases kt with
          | var h =>
              exact OperationTyped.outer (by
                simpa [List.getElem?_append, hl] using h)
  | arr a b ia ib =>
      cases kt with
      | arr ka kb =>
          by_cases hc : cut = true ∧
              ProperCut.eligible locals ambient (.arr a b) = true
          · rw [CanonicalCuts.extractAt, if_pos hc]
            have hk := eligible_kind_eq_star (.arr ka kb) hc.2
            exact OperationTyped.hole
          · rw [CanonicalCuts.extractAt, if_neg hc]
            change OperationTyped ambient locals
              (.arr (CanonicalCuts.extractAt true locals ambient a).operation
                (CanonicalCuts.extractAt true locals ambient b).operation) .star
            exact OperationTyped.arr
              (ia (cut := true) (locals := locals) ka)
              (ib (cut := true) (locals := locals) kb)
  | app f a ihf iha =>
      cases kt with
      | app kf ka =>
          by_cases hc : cut = true ∧
              ProperCut.eligible locals ambient (.app f a) = true
          · rw [CanonicalCuts.extractAt, if_pos hc]
            have hk := eligible_kind_eq_star (.app kf ka) hc.2
            subst k
            exact OperationTyped.hole
          · rw [CanonicalCuts.extractAt, if_neg hc]
            change OperationTyped ambient locals
              (.app (CanonicalCuts.extractAt true locals ambient f).operation
                (CanonicalCuts.extractAt true locals ambient a).operation) _
            exact OperationTyped.app
              (ihf (cut := true) (locals := locals) kf)
              (iha (cut := true) (locals := locals) ka)
  | all q b ih =>
      cases kt with
      | all kb =>
          by_cases hc : cut = true ∧
              ProperCut.eligible locals ambient (.all q b) = true
          · rw [CanonicalCuts.extractAt, if_pos hc]
            have hk := eligible_kind_eq_star (.all kb) hc.2
            exact OperationTyped.hole
          · rw [CanonicalCuts.extractAt, if_neg hc]
            change OperationTyped ambient locals
              (.all q (CanonicalCuts.extractAt true (q :: locals) ambient b).operation) .star
            exact OperationTyped.all
              (ih (cut := true) (locals := q :: locals) kb)
  | abs q b ih =>
      cases kt with
      | abs kb =>
          by_cases hc : cut = true ∧
              ProperCut.eligible locals ambient (.abs q b) = true
          · rw [CanonicalCuts.extractAt, if_pos hc]
            have hk := eligible_kind_eq_star (.abs kb) hc.2
            cases hk
          · rw [CanonicalCuts.extractAt, if_neg hc]
            change OperationTyped ambient locals
              (.abs q (CanonicalCuts.extractAt true (q :: locals) ambient b).operation) _
            exact OperationTyped.abs
              (ih (cut := true) (locals := q :: locals) kb)

theorem extracted_kind {ctx : List Kind} {t : Ty}
    (kt : HasKind ctx t .star) :
    HasKind ctx
      (meaning (CanonicalCuts.extract [] ctx t).operation)
      (BinaryPresentation.operationKind
        (CanonicalCuts.extract [] ctx t).operation.arity) := by
  let p := CanonicalCuts.extract [] ctx t
  have typed : OperationTyped ctx [] p.operation .star := by
    simpa [p, CanonicalCuts.extract] using
      (extractAt_typed false (locals := []) (ambient := ctx) kt)
  have shellTyped := ofOperation_typed typed
  have bodyKind := ShellTyped.realize shellTyped
  have opKind := ShellOperation.operation_kind (d := ctx)
    (s := ofOperation p.operation) (outer := fun i => Ty.var i)
    (by simpa [ShellOperation.opened, p] using bodyKind)
  simpa [meaning, ShellOperation.operation, p] using opKind

/-- The extracted operation, when applied to its canonical children, rebuilds
the original source type. -/
theorem extracted_apply {ctx : List Kind} {t : Ty}
    (kt : HasKind ctx t .star) :
    Conv
      (GenericInterfaceSelectors.applyArgs
        (meaning (CanonicalCuts.extract [] ctx t).operation)
        (CanonicalCuts.extract [] ctx t).children) t := by
  let p := CanonicalCuts.extract [] ctx t
  have scopeOk : ScopedAt 0 (ofOperation p.operation) := by
    change ScopedAt 0 (ofOperation
      (CanonicalCuts.extractAt false [] ctx t).operation)
    exact extracted_scoped false [] ctx t
  have applied := ShellOperation.operation_apply scopeOk
    (fun i => Ty.var i) (planHoles p)
  have values : List.ofFn (planHoles p) = p.children := by
    exact ofFn_valueAt p.complete
  have source : (ofOperation p.operation).run 0 (planHoles p) = t := by
    exact (Plan.run_agree p 0).symm.trans (CanonicalCuts.run_extract kt)
  have applied' : Conv
      (GenericInterfaceSelectors.applyArgs
        (ShellOperation.operation (ofOperation p.operation) (fun i => Ty.var i))
        (List.ofFn (planHoles p)))
      ((ofOperation p.operation).run 0 (planHoles p)) := by
    simpa only [GenericInterfaceSelectors.applyVector, runWith_var] using applied
  change Conv (GenericInterfaceSelectors.applyArgs
    (ShellOperation.operation (ofOperation p.operation) (fun i => Ty.var i))
    p.children) t
  rw [← values]
  exact applied'.trans (source ▸ Conv.refl)

end FrontierResearch.Lowering.CanonicalOperation
