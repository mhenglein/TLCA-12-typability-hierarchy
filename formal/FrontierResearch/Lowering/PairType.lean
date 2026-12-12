import FrontierResearch.Lowering.RoundPair

/-! The endpoint assigns types to the complete leading sequence of
lambdas, including any that first appear in round two. -/
namespace FrontierResearch.Lowering.PairType
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open RoundPairTyping (fresh extendTypes Head)

/-- A called parameter needs ⊥. An uncalled one admits an arbitrary
type. Only the body of a leading lambda needs further inspection. -/
def code (e : Nat → Ty) : Term → Ty
  | .var i => e i
  | .app _ _ => bottom
  | .lam c =>
    if calls 0 c then .arr bottom (code (extendTypes bottom e) c)
    else .all .star (.arr (.var 0) (code (fresh e) c))

abbrev canonical := code (fun _ => bottom)

private theorem var_ren (m : Term) (r : Nat → Nat) (i : Nat) :
    rename r m = .var i ↔ ∃ j, m = .var j ∧ r j = i := by
  cases m <;> simp [rename]

theorem ren_calls (m : Term) (r : Nat → Nat) (i : Nat) :
    calls i (rename r m) = true ↔ ∃ j, r j = i ∧ calls j m = true := by
  induction m generalizing r i with
  | var => simp [rename,calls]
  | lam b ih =>
    change calls (i+1) (rename (upRen r) b) = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨_|j,h,d⟩
      · contradiction
      · exact ⟨j,Nat.succ.inj h,d⟩
    · rintro ⟨j,h,d⟩
      exact ⟨j+1,congrArg Nat.succ h,d⟩
  | app f a l u =>
    change (decide (rename r f = .var i) || calls i (rename r f) || calls i (rename r a)) = true ↔ _
    simp only [Bool.or_eq_true,decide_eq_true_eq,var_ren,l,u,calls]
    constructor
    · rintro ((⟨j,h,d⟩ | ⟨j,d,h⟩) | ⟨j,d,h⟩)
      · exact ⟨j,d,.inl (.inl h)⟩
      · exact ⟨j,d,.inl (.inr h)⟩
      · exact ⟨j,d,.inr h⟩
    · rintro ⟨j,d,(h|h)|h⟩
      · exact .inl (.inl ⟨j,h,d⟩)
      · exact .inl (.inr ⟨j,d,h⟩)
      · exact .inr ⟨j,d,h⟩

private theorem subst_calls (m : Term)
    (quiet : ∀ j, calls i (s j) = false) (hit : ∀ j, s j = .var i ↔ j = i) :
    calls i (subst s m) = calls i m := by
  induction m generalizing s i with
  | var j => exact quiet j
  | lam b ih =>
    apply ih (s := lift s) (i := i+1)
    · rintro (_|j)
      · rfl
      · apply Bool.eq_false_iff.mpr
        change calls (i+1) (rename Nat.succ (s j)) = true → False
        rw [ren_calls]
        simp [quiet]
    · rintro (_|j)
      · simp [lift]
      · simp [lift,var_ren,hit]
  | app f a l u =>
    have eq : subst s f = .var i ↔ f = .var i := by
      cases f <;> simp [subst,hit]
    simp only [subst,calls,eq,l quiet hit,u quiet hit]

theorem protected_calls (s : Nat → Term) (m : Term) :
    calls 0 (subst (lift s) m) = calls 0 m := by
  apply subst_calls
  · rintro (_|j)
    · rfl
    · apply Bool.eq_false_iff.mpr
      simp [lift,ren_calls]
  · rintro (_|j) <;> simp [lift,var_ren]

theorem rename_id_ty (t : Ty) : t.rename id = t := by
  calc
    _ = (t.rename id).subst Ty.var := (ConversionCore.tyIdentity _).symm
    _ = t := by rw [ConversionCore.tySR]; exact ConversionCore.tyIdentity t

end FrontierResearch.Lowering.PairType
