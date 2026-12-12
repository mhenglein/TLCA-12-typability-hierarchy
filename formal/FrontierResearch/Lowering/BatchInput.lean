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

theorem normal_arrow (nf : redexes v = 0) (width : freeWidth v ≤ n) :
    ∃ a, F1.HasType [] (context n) v (.arr bottom a) := by
  have hv := declaration_type nf width
  cases v with
  | var | app => exact ⟨bottom,.inst hv (.arr bottom_kind bottom_kind)⟩
  | lam c =>
    rw [declaration] at hv
    split at hv
    · exact ⟨_,.inst hv bottom_kind⟩
    · exact ⟨_,hv⟩

theorem normal_family (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (passive : ¬ Active v) :
    ∃ r, F1.HasType [] (context n) v (.all .star (.arr (.var 0) r)) := by
  have hv := declaration_type nf width
  cases v with
  | var | app => exact ⟨.var 0,.inst hv (.all (.arr (.var rfl) (.var rfl)))⟩
  | lam c =>
    have test : redexes (inst c Term.identity) = 0 :=
      Decidable.byContradiction (fun h => passive h)
    rw [declaration,if_pos test] at hv
    exact ⟨_,hv⟩

private theorem family_input
    (hv : F1.HasType [] g v (.all .star (.arr (.var 0) r))) :
    ∃ f, F1.HasKind [] f unary ∧ F1.HasType [] g v (input f) := by
  have kr : F1.HasKind [.star] r .star := by
    cases F1.Boundary.typing_is_proper hv with
    | all body => cases body with | arr _ k => exact k
  have k : F1.HasKind [] (.abs .star r) unary := .abs kr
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

private theorem active_input (hv : F1.HasType [] g v (.arr bottom bottom)) :
    F1.HasType [] g v (mixedArg constBottom idConstructor) := by
  have lift := F1Abstraction.type_subst (e := [.star])
    (s := fun i => .var (Nat.succ i)) hv (by simp)
  have eq : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun t => ConversionNormal.substVarRename t Nat.succ
  rw [eq] at lift
  exact .conv (.gen lift) mixed_constant (F1.conv_wellKinded mixed_constant).2

/-- Preserve the actual result of each specialization so it can be used
as the input to a further call. The term context is arbitrary. -/
theorem call_fixed (head : F1.HasType [] g f (.all .star (.arr fixed r)))
    (hv : F1.HasType [] g v (.arr bottom a)) :
    F1.HasType [] g (.app f v) (instantiate r a) := by
  have ka : F1.HasKind [] a .star := by
    cases F1.Boundary.typing_is_proper hv with
    | arr _ resultKind => exact resultKind
  exact .app (.inst head ka) hv

theorem call_flexible (head : F1.HasType [] g f (.all unary (.arr flexible r)))
    (hv : F1.HasType [] g v (.all .star (.arr (.var 0) a))) :
    ∃ F, F1.HasType [] g (.app f v) (instantiate r F) := by
  obtain ⟨F,kF,arg⟩ := family_input hv
  exact ⟨F,.app (.inst head kF) arg⟩

theorem call_mixed (head : F1.HasType [] g f (.all unary (.all unary (.arr mixed r))))
    (h : F1.HasType [] g v (.arr bottom bottom) ∨
      ∃ a, F1.HasType [] g v (.all .star (.arr (.var 0) a))) :
    ∃ F G, (F = Ty.abs .star bottom ∨ F = Ty.abs .star (.var 0)) ∧
      F1.HasType [] g (.app f v)
        (instantiate (r.subst (liftSub (fun | 0 => F | n+1 => .var n))) G) := by
  have supply : ∃ F G, (F = constBottom ∨ F = idConstructor) ∧
      F1.HasKind [] F unary ∧ F1.HasKind [] G unary ∧
      F1.HasType [] g v (mixedArg F G) := by
    rcases h with mono | ⟨a,poly⟩
    · exact ⟨_,_,.inl rfl,constBottom_kind,idConstructor_kind,active_input mono⟩
    · obtain ⟨G,kG,hv⟩ := family_input poly
      have cv := mixed_from_input kG
      exact ⟨_,G,.inr rfl,idConstructor_kind,kG,.conv hv cv (F1.conv_wellKinded cv).2⟩
  obtain ⟨F,G,alt,kF,kG,arg⟩ := supply
  have fn := F1.HasType.inst (F1.HasType.inst head kF) kG
  refine ⟨F,G,alt, .app fn ?_⟩
  have eq := congrArg (fun z => Ty.all .star
    (.arr (.app z (.var 0)) (.app z (.app (G.rename Nat.succ) (.var 0)))))
    (mixed_sub F G)
  exact Eq.mpr (congrArg (F1.HasType [] _ _) eq) arg

theorem from_fixed (hv : F1.HasType [] (context n) v (.arr bottom a)) :
    Serves n (.all .star (.arr fixed r)) v := by
  intro f head
  exact ⟨_,call_fixed head (SubjectPreservation.typing_weaken_head hv _)⟩

theorem from_flexible (h : F1.HasType [] (context n) v (.all .star (.arr (.var 0) a))) :
    Serves n (.all unary (.arr flexible r)) v := by
  intro f head
  obtain ⟨_,typed⟩ := call_flexible head (SubjectPreservation.typing_weaken_head h _)
  exact ⟨_,typed⟩

theorem from_mixed (h : F1.HasType [] (context n) v (.arr bottom bottom) ∨
      ∃ a, F1.HasType [] (context n) v (.all .star (.arr (.var 0) a))) :
    Serves n (.all unary (.all unary (.arr mixed r))) v := by
  intro f head
  have use := @call_mixed _ _ _ (rename Nat.succ v) head
  obtain ⟨_,_,_,typed⟩ := use (by
    rcases h with mono | ⟨a,poly⟩
    · exact .inl (SubjectPreservation.typing_weaken_head mono _)
    · exact .inr ⟨a,SubjectPreservation.typing_weaken_head poly _⟩)
  exact ⟨_,typed⟩

theorem serve_fixed (nf : redexes v = 0) (width : freeWidth v ≤ n) :
    Serves n (.all .star (.arr fixed r)) v := by
  obtain ⟨_,hv⟩ := normal_arrow nf width
  exact from_fixed hv

theorem serve_flexible (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (passive : ¬ Active v) :
    Serves n (.all unary (.arr flexible r)) v := by
  obtain ⟨_,hv⟩ := normal_family nf width passive
  exact from_flexible hv

theorem serve_mixed (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (split : Active v → ¬ Returns v) :
    Serves n (.all unary (.all unary (.arr mixed r))) v := by
  apply from_mixed
  by_cases active : Active v
  · left
    have hv := declaration_type nf width
    have nr := split active
    cases v with
    | var | app => contradiction
    | lam c =>
      have hit : redexes (inst c Term.identity) ≠ 0 := active
      rw [declaration,if_neg hit] at hv
      cases c with
      | lam => exact (nr trivial).elim
      | app => exact hv
      | var i => cases i <;> exact hv
  · exact .inr (normal_family nf width active)

end FrontierResearch.Lowering.BatchInput
