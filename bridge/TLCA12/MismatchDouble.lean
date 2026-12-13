import TLCA12.ReturnExamples
import TLCA12.OffsetClose

/-! A single ordinary typability question implied by every solution
of the substituted variable test, regardless of the two words. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse Scheme Return

variable {X : Type} {D : Alphabet X} {u v : List X} {r : Nat}
  {K : List Kind} {m : Tm}

/-- Apply the same abstraction twice via one shared declaration. -/
def twice (m : Tm) : Tm :=
  .ap (.lam (.lam (.ap (.var 1) (.ap (.var 1) (.var 0))))) (.lam m)

def Sol (D : Alphabet X) (r : Nat) (u v : List X) (m : Tm) :=
  At D r (loop u v) (fun _ => some m)

theorem sol_iff : Sol D r u v m ↔
    ∃ (K : List Kind) (S : Action D r K) (A B : Con K .star),
      B.Fits r ∧ Ranked r [B] m A ∧ Ranked r [S.run u A] (.var 0) (S.run v B) := by
  constructor
  · rintro ⟨K,S,A,B,h⟩
    exact ⟨K,S,A (),B (),h.input (),h.term () m rfl,h.edge ()⟩
  · rintro ⟨K,S,A,B,b,h,e⟩
    refine ⟨K,S,fun _ => A,fun _ => B,fun _ => h.fits,fun _ => b,?_,fun _ => e⟩
    intro _ t eq
    cases eq
    exact h

theorem useAt {A B : Con K .star} {Γ : OCtx K} {t : Tm}
    (e : Ranked r [A] (.var 0) B) (h : Ranked r Γ t A) : Ranked r Γ t B := by
  apply e.cut (fun _ => t)
  intro i T eq _
  cases i with
  | zero =>
    have he : A = T := by simpa using eq
    exact he ▸ h
  | succ i => simp at eq

theorem encode (h : Sol D r u v m) : Ordinary r 0 (twice m) := by
  obtain ⟨K,S,A,B,b,body,edge⟩ := sol_iff.mp h
  obtain ⟨W,δ,ρ,bounded,ok,back⟩ := restrict r K
  let E := Con.arr B A
  have fit : E.Fits r := ⟨b,body.fits⟩
  let C := close (E.sub δ)
  have c : C.Fits r := close_fits bounded (fit.sub ok)
  have hc : Ranked r ([] : OCtx []) (.lam m) C :=
    bindAll (Γ := []) bounded ((Ranked.lam body b).sub δ ok)
  let U := C.ren (fromEmpty K)
  let Γ := [S.run u B,U]
  have call (w : List X) :
      Ranked r Γ (.var 1) (.arr (S.run w B) (S.run w A)) := by
    have hf : Ranked r Γ (.var 1) U := .var rfl (c.ren _)
    have step := eliminate (P := E.sub δ) bounded hf
      (fun ⦃_⦄ x => S.seq w (ρ x)) (fun ⦃_⦄ x hx => S.bound w (ρ x) hx)
    have eq := congrArg (Con.sub (S.seq w)) (back E fit)
    rw [Con.ren_sub] at eq
    rw [eq] at step
    simpa only [E,Con.sub,Action.seq_eq] using step
  have x : Ranked r Γ (.var 0) (S.run u B) := .var rfl (S.fit u b)
  have chain := Ranked.ap (call v) (useAt edge (.ap (call u) x))
  exact ⟨K,[],_,rfl,.ap (.lam (.lam chain x.fits) (c.ren _)) (hc.ren (fromEmpty K))⟩

theorem lower_twice (h : Ordinary r 0 (twice m)) :
    ∃ T : Con [] .star, Ranked 1 [] (twice m) T := by
  obtain ⟨_,_,_,l,g⟩ := h
  exact inputs (descend ⟨_,_,_,l,g.omega⟩ (Nat.le_refl 1))

end TLCA12.Offset.Mismatch
