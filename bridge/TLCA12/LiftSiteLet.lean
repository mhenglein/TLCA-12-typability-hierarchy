import TLCA12.FoldBind
import TLCA12.MismatchDouble

/-! Attach a one-input consumer to a supplier while returning the
supplier's value. The result declaration may be an instance of
the actual intermediate type. Keep the full variable judgement. -/
namespace TLCA12.Offset.LiftSite.Sink
open FomegaCollapse

def attach (k : Nat) (m n : Tm) : Tm :=
  .ap (.lam (.ap (.lam (.var 1)) (n.ren (Fold.hide 1 k)))) m

theorem attach_iff {K : List Kind} {i : Nat} {Γ : OCtx K} {R : Con K .star} {m n : Tm} :
    Ranked i Γ (attach Γ.length m n) R ↔
      ∃ P Q, Ranked i Γ m P ∧ Ranked i [P] n Q ∧ Ranked i [P] (.var 0) R := by
  constructor
  · intro h
    obtain ⟨P,f,g⟩ := Fold.split h
    obtain ⟨Q,b,v⟩ := Fold.split g
    exact ⟨P,Q,f,(Fold.restrict (Δ := [P]) (Γ := Γ)).mp b,
      (Fold.restrict (Δ := [P]) (Γ := Γ) (m := .var 0)).mp (v.beta b)⟩
  · rintro ⟨P,Q,f,g,v⟩
    apply Mismatch.useAt v
    exact Fold.let_iff.mpr ⟨P,f,Fold.let_iff.mpr ⟨Q,
      (Fold.restrict (Δ := [P]) (Γ := Γ)).mpr g,.var rfl f.fits⟩⟩

end TLCA12.Offset.LiftSite.Sink
