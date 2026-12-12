import FrontierResearch.Lowering.BatchSpec

/-! Specialize the common domain at a normal input. All free term
variables keep type bottom, including those shared with the operator. -/
namespace FrontierResearch.Lowering.BatchInput
open BatchSpec

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open CriticalPositiveCall (declaration declaration_type)
open RoundPairSelf (input)

private theorem bottom_kind : F1.HasKind [] bottom .star := .all (.var rfl)

private theorem input_kind (h : F1.HasKind [] f unary) :
    F1.HasKind [] (input f) .star :=
  .all (.arr (.var rfl)
    (F1.HasKind.app (F1.Boundary.kind_rename h (fun {_ _} h => h)) (.var rfl)))

private theorem package_result (h : F1.HasKind [.star] r .star) :
    F1.Conv [] .star (.all .star (.arr (.var 0) r)) (input (.abs .star r)) := by
  have up : F1.HasKind [.star, .star] (r.rename (upRen Nat.succ)) .star :=
    F1.Boundary.kind_rename h (by
      intro i k look
      cases i with
      | zero => exact look
      | succ i => exact look)
  have eq : instantiate (r.rename (upRen Nat.succ)) (.var 0) = r := by
    unfold instantiate
    rw [ConversionCore.tySR]
    apply Eq.trans _ (ConversionCore.tyIdentity r)
    congr 1
    funext i
    cases i <;> rfl
  have ki : F1.HasKind [.star]
      (instantiate (r.rename (upRen Nat.succ)) (.var 0)) .star := eq.symm ▸ h
  have beta := F1.Conv.beta up
    (F1.HasKind.var (i := 0) (k := .star) (by rfl)) ki
  rw [eq] at beta
  exact .all (.arr (.refl (.var rfl)) beta.sym)

private theorem normal_arrow (nf : redexes v = 0) (width : freeWidth v ≤ n) :
    ∃ a, F1.HasType [] (context n) v (.arr bottom a) := by
  have hv := declaration_type nf width
  cases v with
  | var | app => exact ⟨bottom,.inst hv (.arr bottom_kind bottom_kind)⟩
  | lam c =>
    rw [declaration] at hv
    split at hv
    · exact ⟨_,.inst hv bottom_kind⟩
    · exact ⟨_,hv⟩

private theorem passive_input (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (passive : ¬ Active v) :
    ∃ f, F1.HasKind [] f unary ∧
      F1.HasType [] (context n) v (input f) := by
  have hv := declaration_type nf width
  cases v with
  | var | app =>
    have kid : F1.HasKind [] (.abs .star (.var 0)) unary := .abs (.var rfl)
    exact ⟨_,kid,.inst hv (input_kind kid)⟩
  | lam c =>
    have test : redexes (inst c Term.identity) = 0 :=
      Decidable.byContradiction (fun h => passive h)
    rw [declaration,if_pos test] at hv
    have kr : F1.HasKind [.star] (CriticalPositiveCall.result (.var 0) c) .star := by
      cases F1.Boundary.typing_is_proper hv with
      | all body => cases body with | arr _ k => exact k
    have k : F1.HasKind [] (.abs .star (CriticalPositiveCall.result (.var 0) c)) unary :=
      .abs kr
    exact ⟨_,k,.conv hv (package_result kr) (input_kind k)⟩

private def constBottom : Ty := .abs .star bottom
private def idConstructor : Ty := .abs .star (.var 0)

private def mixedArg (f g : Ty) : Ty :=
  .all .star (.arr (.app (f.rename Nat.succ) (.var 0))
    (.app (f.rename Nat.succ)
      (.app (g.rename Nat.succ) (.var 0))))

-- The outer constructor crosses both the G binder and the A binder.
-- Substituting G removes the first of these two shifts.
private theorem mixed_sub (f : Ty) (g : Ty) :
    Ty.subst (liftSub (fun | 0 => g | n+1 => .var n))
      (Ty.rename Nat.succ (Ty.rename Nat.succ f)) =
      Ty.rename Nat.succ f := by
  rw [ConversionCore.tySR]
  rw [ConversionCore.tySR]
  have eq : (fun i =>
      liftSub (fun | 0 => g | n+1 => .var n) (i+2)) =
      (fun i => .var (Nat.succ i)) := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact ConversionNormal.substVarRename f Nat.succ

private theorem constBottom_kind : F1.HasKind [] constBottom unary :=
  .abs (.all (.var rfl))

private theorem idConstructor_kind : F1.HasKind [] idConstructor unary :=
  .abs (.var rfl)

private theorem mixed_constant :
    F1.Conv [] .star (Ty.all .star (.arr bottom bottom))
      (mixedArg constBottom idConstructor) := by
  have kb {d} : F1.HasKind d bottom .star := .all (.var rfl)
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kia : F1.HasKind [.star] (.app idConstructor (.var 0)) .star :=
    .app (.abs (.var rfl)) ka
  exact .all (.arr (.sym (.beta kb ka kb)) (.sym (.beta kb kia kb)))

private theorem mixed_from_input (kf : F1.HasKind [] f unary) :
    F1.Conv [] .star (input f) (mixedArg idConstructor f) := by
  have kvar : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kfa : F1.HasKind [.star] (.app (f.rename Nat.succ) (.var 0)) .star :=
    .app (F1.Boundary.kind_rename kf (fun {_ _} h => h)) ka
  exact .all (.arr (.sym (.beta kvar ka ka)) (.sym (.beta kvar kfa kfa)))

private theorem active_input (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (active : Active v) (split : Active v → ¬ Returns v) :
    ∃ f g, F1.HasKind [] f unary ∧ F1.HasKind [] g unary ∧
      F1.HasType [] (context n) v (mixedArg f g) := by
  cases v with
  | var i => simp [Active] at active
  | app f u => simp [Active] at active
  | lam c =>
    have noReturn : ¬ Returns (.lam c) := split active
    cases c with
    | var i =>
      exfalso
      apply active
      cases i <;> rfl
    | lam b => exact (noReturn trivial).elim
    | app f u =>
      have hv := declaration_type (u := .lam (.app f u)) nf width
      have hactive : ¬ redexes (inst (.app f u) Term.identity) = 0 := active
      have hv' : F1.HasType [] (context n) (.lam (.app f u))
          (.arr bottom bottom) := by
        simpa [declaration, hactive, CriticalPositiveCall.result,
          CriticalPositiveCall.output] using hv
      have lifted : F1.HasType [.star]
          (List.map (Ty.rename Nat.succ) (context n)) (Term.lam (.app f u))
          (.arr bottom bottom) := by
        simpa [context, bottom, Ty.rename, upRen] using
          CriticalHead.empty_to_kinds hv'
      have generalized := F1.HasType.gen lifted
      have argument := F1.HasType.conv generalized mixed_constant
        (F1.conv_wellKinded mixed_constant).2
      exact ⟨constBottom, idConstructor, constBottom_kind,
        idConstructor_kind, argument⟩

theorem serve_fixed (nf : redexes v = 0) (width : freeWidth v ≤ n) :
    Serves n (.all .star (.arr fixed r)) v := by
  intro f head
  obtain ⟨a, hv⟩ := normal_arrow nf width
  have ka : F1.HasKind [] a .star := by
    cases F1.Boundary.typing_is_proper hv with
    | arr _ resultKind => exact resultKind
  have arg := SubjectPreservation.typing_weaken_head hv (.all .star (.arr fixed r))
  have fn := F1.HasType.inst head ka
  simp only [instantiate, Ty.subst, fixed] at fn
  exact ⟨_, .app fn arg⟩

theorem serve_flexible (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (passive : ¬ Active v) :
    Serves n (.all unary (.arr flexible r)) v := by
  intro f head
  obtain ⟨inputF, kF, hv⟩ := passive_input nf width passive
  have arg := SubjectPreservation.typing_weaken_head hv
    (.all unary (.arr flexible r))
  have fn := F1.HasType.inst head kF
  simp only [instantiate, Ty.subst, flexible] at fn
  exact ⟨_, .app fn arg⟩

theorem serve_mixed (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (split : Active v → ¬ Returns v) :
    Serves n (.all unary (.all unary (.arr mixed r))) v := by
  have supply : ∃ F G, F1.HasKind [] F unary ∧ F1.HasKind [] G unary ∧
      F1.HasType [] (context n) v (mixedArg F G) := by
    by_cases active : Active v
    · exact active_input nf width active split
    · obtain ⟨G,kG,hv⟩ := passive_input nf width active
      have cv := mixed_from_input kG
      exact ⟨_,G,idConstructor_kind,kG,.conv hv cv (F1.conv_wellKinded cv).2⟩
  intro f head
  obtain ⟨F,G,kF,kG,hv⟩ := supply
  have arg := SubjectPreservation.typing_weaken_head hv (.all unary (.all unary (.arr mixed r)))
  have fn := F1.HasType.inst (F1.HasType.inst head kF) kG
  refine ⟨_, .app fn ?_⟩
  have eq := congrArg (fun z => Ty.all .star
    (.arr (.app z (.var 0)) (.app z (.app (G.rename Nat.succ) (.var 0)))))
    (mixed_sub F G)
  exact Eq.mpr (congrArg (F1.HasType [] _ _) eq) arg

end FrontierResearch.Lowering.BatchInput
