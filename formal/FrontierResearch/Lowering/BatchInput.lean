import FrontierResearch.Lowering.BatchSpec

namespace FrontierResearch.Lowering.Batch

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator CriticalDemands
open FreeHeadLowering (bottom)
open NormalHead (Develop)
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
  cases v with
  | var i =>
    have hv := declaration_type (u := .var i) nf width
    have ka : F1.HasKind [] (.arr bottom bottom) .star := .arr bottom_kind bottom_kind
    refine ⟨bottom, ?_⟩
    simpa [declaration, bottom, instantiate, Ty.subst] using F1.HasType.inst hv ka
  | app f u =>
    have hv := declaration_type (u := .app f u) nf width
    have ka : F1.HasKind [] (.arr bottom bottom) .star := .arr bottom_kind bottom_kind
    refine ⟨bottom, ?_⟩
    simpa [declaration, bottom, instantiate, Ty.subst] using F1.HasType.inst hv ka
  | lam c =>
    have hv := declaration_type (u := .lam c) nf width
    by_cases h : redexes (inst c Term.identity) = 0
    · have hv' : F1.HasType [] (context n) (.lam c)
          (.all .star (.arr (.var 0) (CriticalPositiveCall.result (.var 0) c))) := by
        simpa [declaration, h] using hv
      exact ⟨_, F1.HasType.inst hv' bottom_kind⟩
    · have hv' : F1.HasType [] (context n) (.lam c)
          (.arr bottom (CriticalPositiveCall.result bottom c)) := by
        simpa [declaration, h] using hv
      exact ⟨_, hv'⟩

private theorem passive_input (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (passive : ¬ Active v) :
    ∃ f, F1.HasKind [] f unary ∧
      F1.HasType [] (context n) v (input f) := by
  cases v with
  | var i =>
    have hv := declaration_type (u := .var i) nf width
    let idf : Ty := .abs .star (.var 0)
    have kif : F1.HasKind [] idf unary := .abs (.var rfl)
    have ki := input_kind kif
    refine ⟨idf, kif, ?_⟩
    simpa [idf, declaration, bottom, instantiate, Ty.subst, input] using
      F1.HasType.inst hv ki
  | app f u =>
    have hv := declaration_type (u := .app f u) nf width
    let idf : Ty := .abs .star (.var 0)
    have kif : F1.HasKind [] idf unary := .abs (.var rfl)
    have ki := input_kind kif
    refine ⟨idf, kif, ?_⟩
    simpa [idf, declaration, bottom, instantiate, Ty.subst, input] using
      F1.HasType.inst hv ki
  | lam c =>
    have hzero : redexes (inst c Term.identity) = 0 := by
      apply Classical.byContradiction
      intro hne
      exact passive hne
    have hv := declaration_type (u := .lam c) nf width
    have hv' : F1.HasType [] (context n) (.lam c)
        (.all .star (.arr (.var 0) (CriticalPositiveCall.result (.var 0) c))) := by
      simpa [declaration, hzero] using hv
    have kp := F1.Boundary.typing_is_proper hv'
    have kr : F1.HasKind [.star] (CriticalPositiveCall.result (.var 0) c) .star := by
      cases kp with
      | all body =>
        cases body with
        | arr _ resultKind => exact resultKind
    let f : Ty := .abs .star (CriticalPositiveCall.result (.var 0) c)
    have kf : F1.HasKind [] f unary := by
      exact .abs kr
    refine ⟨f, kf, ?_⟩
    exact .conv hv' (package_result kr)
      (F1.conv_wellKinded (package_result kr)).2

private def constBottom : Ty := .abs .star bottom
private def idConstructor : Ty := .abs .star (.var 0)

private def mixedArg (f g : Ty) : Ty :=
  .all .star (.arr (.app (f.rename Nat.succ) (.var 0))
    (.app (f.rename Nat.succ)
      (.app (g.rename Nat.succ) (.var 0))))

private theorem subst_var_rename (r : Nat → Nat) (t : Ty) :
    Ty.subst (fun i => .var (r i)) t = Ty.rename r t := by
  induction t generalizing r with
  | var i => rfl
  | arr a b ia ib => simp only [Ty.subst, Ty.rename, ia, ib]
  | app f a ihf iha => simp only [Ty.subst, Ty.rename, ihf, iha]
  | all k b ih =>
    simp only [Ty.subst, Ty.rename]
    have e : liftSub (fun i => .var (r i)) =
        (fun i => .var (upRen r i)) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact congrArg (Ty.all k) (ih (upRen r))
  | abs k b ih =>
    simp only [Ty.subst, Ty.rename]
    have e : liftSub (fun i => .var (r i)) =
        (fun i => .var (upRen r i)) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact congrArg (Ty.abs k) (ih (upRen r))

private theorem closed_mixed_sub (_h : F1.HasKind [] f unary) (g : Ty) :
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
  exact subst_var_rename Nat.succ f

private theorem constBottom_kind : F1.HasKind [] constBottom unary :=
  .abs (.all (.var rfl))

private theorem idConstructor_kind : F1.HasKind [] idConstructor unary :=
  .abs (.var rfl)

private theorem mixed_constant :
    F1.Conv [] .star (Ty.all .star (.arr bottom bottom))
      (mixedArg constBottom idConstructor) := by
  have kBody : F1.HasKind [.star, .star] bottom .star := .all (.var rfl)
  have kVar : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kConstArg : F1.HasKind [.star]
      (.app idConstructor (.var 0)) .star :=
    .app (.abs (.var rfl)) (.var rfl)
  have betaDom : F1.Conv [.star] .star
      (.app constBottom (.var 0)) bottom := by
    apply F1.Conv.beta
    · exact kBody
    · exact kVar
    · simpa [constBottom, bottom, instantiate, Ty.subst, liftSub] using
        (show F1.HasKind [.star] bottom .star from .all (.var rfl))
  have betaCod : F1.Conv [.star] .star
      (.app constBottom (.app idConstructor (.var 0))) bottom := by
    apply F1.Conv.beta
    · exact kBody
    · exact kConstArg
    · simpa [constBottom, bottom, instantiate, Ty.subst, liftSub] using
        (show F1.HasKind [.star] bottom .star from .all (.var rfl))
  apply F1.Conv.all
  apply F1.Conv.arr
  · simpa [mixedArg, constBottom, Ty.rename, upRen, bottom] using betaDom.sym
  · simpa [mixedArg, constBottom, idConstructor, Ty.rename, upRen, bottom] using betaCod.sym

private theorem mixed_from_input (kf : F1.HasKind [] f unary) :
    F1.Conv [] .star (input f) (mixedArg idConstructor f) := by
  have kf' : F1.HasKind [.star] (f.rename Nat.succ) unary :=
    F1.Boundary.kind_rename kf (fun {_ _} h => by simp at h)
  have betaDom : F1.Conv [.star] .star
      (.app idConstructor (.var 0)) (.var 0) := by
    apply F1.Conv.beta
    · exact .var rfl
    · exact .var rfl
    · exact .var rfl
  have kfArg : F1.HasKind [.star]
      (.app (f.rename Nat.succ) (.var 0)) .star :=
    .app kf' (.var rfl)
  have betaCod : F1.Conv [.star] .star
      (.app idConstructor (.app (f.rename Nat.succ) (.var 0)))
      (.app (f.rename Nat.succ) (.var 0)) := by
    apply F1.Conv.beta
    · exact .var rfl
    · exact kfArg
    · exact kfArg
  apply F1.Conv.all
  apply F1.Conv.arr
  · simpa [input, mixedArg, idConstructor, Ty.rename, upRen] using betaDom.sym
  · simpa [input, mixedArg, idConstructor, Ty.rename, upRen] using betaCod.sym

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
  intro f head
  by_cases active : Active v
  · obtain ⟨f0, g0, kf0, kg0, hv⟩ := active_input nf width active split
    have arg := SubjectPreservation.typing_weaken_head hv
      (.all unary (.all unary (.arr mixed r)))
    have fn := F1.HasType.inst (F1.HasType.inst head kf0) kg0
    refine ⟨_, .app fn ?_⟩
    have eq := congrArg (fun z => Ty.all .star
      (.arr (.app z (.var 0)) (.app z (.app (g0.rename Nat.succ) (.var 0)))))
      (closed_mixed_sub kf0 g0)
    exact Eq.mpr (congrArg (F1.HasType [] _ _) eq) arg
  · obtain ⟨g0, kg0, hv⟩ := passive_input nf width active
    have kf0 := idConstructor_kind
    have inputToMixed := mixed_from_input kg0
    have hv' := F1.HasType.conv hv inputToMixed
      (F1.conv_wellKinded inputToMixed).2
    have arg := SubjectPreservation.typing_weaken_head hv'
      (.all unary (.all unary (.arr mixed r)))
    have fn := F1.HasType.inst (F1.HasType.inst head kf0) kg0
    refine ⟨_, .app fn ?_⟩
    have eq := congrArg (fun z => Ty.all .star
      (.arr (.app z (.var 0)) (.app z (.app (g0.rename Nat.succ) (.var 0)))))
      (closed_mixed_sub kf0 g0)
    exact Eq.mpr (congrArg (F1.HasType [] _ _) eq) arg

end FrontierResearch.Lowering.Batch
