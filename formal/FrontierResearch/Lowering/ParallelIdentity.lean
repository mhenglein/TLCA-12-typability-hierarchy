import FrontierResearch.Lowering.BottomCalls

/-! Follow newly exposed identity calls in a parallel round on a contractum.
Unselected occurrences retain the original declaration by ordinary lookup. -/
namespace FrontierResearch.Lowering.ParallelIdentity
open Problem5 Problem5.Omega Subject SubjectPreservation
open CriticalDemands CallCompatibleIdentity ParallelHead

private abbrev bot := FreeHeadLowering.bottom
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)

/-- Some names remain variables in the contractum. A missing name denotes
the closed identity that replaced it. -/
private def value : Option Nat → Term
  | none => Term.identity
  | some i => .var i

private def plug (env : Nat → Option Nat) (m : Term) : Term := subst (fun j => value (env j)) m

private def under (env : Nat → Option Nat) : Nat → Option Nat
  | 0 => some 0
  | j+1 => (env j).map Nat.succ

private theorem plug_lam (b : Term) (env : Nat → Option Nat) :
    plug env (.lam b) = .lam (plug (under env) b) := by
  unfold plug
  simp only [subst, Term.lam.injEq]
  congr 1
  funext j
  cases j with
  | zero => rfl
  | succ j => cases h : env j <;> simp [lift,under,h,value,Term.identity,rename,upRen]

private abbrev Actors (d : List Kind) (g : List Ty) (env : Nat → Option Nat) :=
  ∀ j, env j = none → ∃ p, F1.HasType d g (.var j) p ∧ BottomCalls.Passes p

private abbrev Names (d : List Kind) (g : List Ty) (env : Nat → Option Nat) (i : Nat) :=
  ∀ j, env j = some i → F1.HasType d g (.var j) bot

private theorem under_actors (acts : Actors d g env) (p : Ty) :
    Actors d (p :: g) (under env) := by
  intro j here
  cases j with
  | zero => cases here
  | succ j =>
    have absent : env j = none := by
      cases h : env j <;> simp_all [under]
    obtain ⟨q,typed,calls⟩ := acts j absent
    exact ⟨q,typing_weaken_head typed p,calls⟩

private theorem outer_names (names : Names d g env i) (p : Ty) :
    Names d (p :: g) (under env) (i+1) := by
  intro j here
  cases j with
  | zero => cases here
  | succ j =>
    have same : env j = some i := by
      cases h : env j <;> simp_all [under]
    exact typing_weaken_head (names j same) p

private theorem binder_name : Names d (bot :: g) (under env) 0 := by
  intro j here
  cases j with
  | zero => exact .var rfl kb
  | succ j => cases h : env j <;> simp [under,h] at here

/-- Recover the source's result from the computed head in a copy where
marked variables have been replaced by I. In the source their declarations
must pass a bottom argument through to the result. This permits any number of bare uses. -/
private theorem marked (m : Term) (env : Nat → Option Nat)
    (seen : origin (plug env m) = some i)
    (source : F1.HasType d g m old) (wf : WellFormed d g)
    (acts : Actors d g env) (names : Names d g env i) (kt : F1.HasKind d t .star) :
    F1.HasType d g m t := by
  cases m with
  | var j =>
    cases h : env j with
    | none => simp [plug,subst,h,value,Term.identity,origin] at seen
    | some k =>
      have eq : k = i := by simpa [plug,subst,h,value,origin] using seen
      exact .inst (names j (eq ▸ h)) kt
  | lam b => rw [plug_lam] at seen; cases seen
  | app f v =>
    obtain ⟨a,_,fn,arg⟩ := SpliceFirst.app_parts source rfl
    cases f with
    | var j =>
      cases h : env j with
      | none =>
        have hit : origin (plug env v) = some i := by
          simpa only [plug,subst,h,value,Term.identity,origin,select] using seen
        obtain ⟨_,operator,call⟩ := acts j h
        exact .inst (call operator (marked v env hit arg wf acts names kb)) kt
      | some k =>
        have eq : k = i := by simpa [plug,subst,h,value,origin] using seen
        exact .app (.inst (names j (eq ▸ h)) (.arr (F1.Boundary.typing_is_proper arg) kt)) arg
    | app f u =>
      have hit : origin (plug env (.app f u)) = some i := seen
      exact .app (marked (.app f u) env hit fn wf acts names
        (.arr (F1.Boundary.typing_is_proper arg) kt)) arg
    | lam b =>
      change origin (.app (plug env (.lam b)) (plug env v)) = some i at seen
      rw [plug_lam] at seen
      change select (origin (plug (under env) b)) (origin (plug env v)) = some i at seen
      obtain ⟨p,_,body,domain,_⟩ := F1Abstraction.arrow_view fn
      have kp := (F1.conv_wellKinded domain).2
      cases hb : origin (plug (under env) b) with
      | none => simp [hb,select] at seen
      | some j =>
        cases j with
        | zero =>
          have hit : origin (plug env v) = some i := by simpa [hb,select] using seen
          have argBot := marked v env hit arg wf acts names kb
          have oldBody := replace_parameter body kp wf (.inst (.var rfl kb) kp)
          have bodyNew := marked b (under env) hb oldBody (cons_wf kb wf)
            (under_actors acts bot) binder_name kt
          exact .app (.lam kb bodyNew) argBot
        | succ j =>
          have eq : j = i := by simpa [hb,select] using seen
          subst j
          have restored := marked b (under env) hb body (cons_wf kp wf)
            (under_actors acts p) (outer_names names p) kt
          exact .app (.lam kp restored) (.conv arg domain kp)
termination_by sizeOf m

private def identityEnv : Nat → Option Nat
  | 0 => none
  | j+1 => some j

private theorem plug_identity (b : Term) : plug identityEnv b = inst b Term.identity := by
  unfold plug inst
  congr 1
  funext j
  cases j <;> rfl

/-- The identity in the head test marks which calls need to transmit
bottom. The actual operand u need only supply one suitable declaration. -/
theorem from_body (seen : origin (inst b Term.identity) = some i)
    (body : F1.HasType [] (a :: g) b old) (ka : F1.HasKind [] a .star)
    (wf : WellFormed [] g) (name : F1.HasType [] g (.var i) bot)
    (supplier : F1.HasType [] g u p) (use : Serves p a) (calls : BottomCalls.Passes p)
    (kt : F1.HasKind [] t .star) : F1.HasType [] g (.app (.lam b) u) t := by
  have kp := F1.Boundary.typing_is_proper supplier
  have lookup : F1.HasType [] (p :: g) (.var 0) p := .var rfl kp
  have oldBody := replace_parameter body ka wf (use_at use lookup)
  have actors : Actors [] (p :: g) identityEnv := by
    intro j h
    cases j with
    | zero => exact ⟨p,lookup,calls⟩
    | succ => cases h
  have names : Names [] (p :: g) identityEnv i := by
    intro j h
    cases j with
    | zero => cases h
    | succ j => cases h; exact typing_weaken_head name p
  have restored := marked b identityEnv ((plug_identity b).symm ▸ seen) oldBody
    (cons_wf kp wf) actors names kt
  exact .app (.lam kp restored) supplier

/-- An operand may offer a new declaration for each possible source
declaration. The whole body is replayed with one choice of p. -/
theorem shared (seen : origin (inst b Term.identity) = some i)
    (src : F1.HasType [] g (.app (.lam b) u) old) (wf : WellFormed [] g)
    (name : F1.HasType [] g (.var i) bot) (kt : F1.HasKind [] t .star)
    (supply : ∀ a, F1.HasType [] g u a →
      ∃ p, F1.HasType [] g u p ∧ Serves p a ∧ BottomCalls.Passes p) :
    F1.HasType [] g (.app (.lam b) u) t := by
  obtain ⟨_,_,fn,arg⟩ := SpliceFirst.app_parts src rfl
  obtain ⟨a,_,body,domain,_⟩ := F1Abstraction.arrow_view fn
  have ka := (F1.conv_wellKinded domain).2
  obtain ⟨_,supplier,use,calls⟩ := supply a (.conv arg domain ka)
  exact from_body seen body ka wf name supplier use calls kt

/-- Start with any existing typing of the original application. If a single
parallel round on the contractum exposes a name that can take bottom,
retype the unreduced application at any proper result in the same context. -/
theorem root (seen : origin (inst b Term.identity) = some i)
    (src : F1.HasType [] g (.app (.lam b) Term.identity) old) (wf : WellFormed [] g)
    (name : F1.HasType [] g (.var i) bot) (kt : F1.HasKind [] t .star) :
    F1.HasType [] g (.app (.lam b) Term.identity) t := by
  apply shared seen src wf name kt
  intro a arg
  have original : F1.HasType [] [] Term.identity a := by
    simpa using FixedOperator.take_context arg (n := 0) (by decide)
  obtain ⟨p,identity,use,calls⟩ := one_bare original
  have supplier : F1.HasType [] g Term.identity p := by
    simpa only [rename_id] using typing_rename identity id (g' := g) (by simp)
  exact ⟨p,supplier,use,BottomCalls.of_calls calls⟩

theorem at_bottom (seen : origin (inst b Term.identity) = some i)
    (typed : F1.Typable (.app (.lam b) Term.identity)) :
    FreeOperand.AtBottom (.app (.lam b) Term.identity) := by
  let n := max (SingleRedex.freeWidth (.app (.lam b) Term.identity)) (i+1)
  obtain ⟨_,src⟩ := CriticalHead.common_context (n := n) typed (Nat.le_max_left ..)
  have lt : i < n := Nat.lt_of_succ_le (Nat.le_max_right ..)
  exact ⟨n,root seen src (fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb)
    (.var (by simp [context,lt]) kb) kb⟩

end FrontierResearch.Lowering.ParallelIdentity
