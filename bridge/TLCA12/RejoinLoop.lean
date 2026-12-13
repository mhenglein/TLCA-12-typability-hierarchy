import TLCA12.OffsetCut

/-! A reusable family of closed normal terms whose self-application is
always untypable.  The family is useful when a shared declaration is
reached through incompatible paths. -/
namespace TLCA12.Offset.Rejoin
open FomegaCollapse

def wrap {K : List Kind} : Nat → Con K .star → Con K .star
  | 0, A => A
  | n + 1, A => .arr (wrap n A) (Fan.name K)

def badTerm : Nat → Tm
  | 0 => Fan.delta
  | n + 1 => .lam (.ap (.var 0) (badTerm n))

theorem badSub (n : Nat) (s : Nat → Tm) :
    (badTerm n).sub s = badTerm n := by
  induction n generalizing s with
  | zero => simp [badTerm, Fan.delta, Tm.sub, Tm.lift]
  | succ n ih => simp [badTerm, Tm.sub, Tm.lift, ih (Tm.lift s)]

theorem badRen (n : Nat) (ρ : Nat → Nat) :
    (badTerm n).ren ρ = badTerm n := by
  induction n generalizing ρ with
  | zero => simp [badTerm, Fan.delta, Tm.ren, Tm.up]
  | succ n ih => simp [badTerm, Tm.ren, Tm.up, ih (Tm.up ρ)]

theorem wrap_succ {K : List Kind} (n : Nat) (A : Con K .star) :
    wrap (n + 1) A = .arr (wrap n A) (Fan.name K) := rfl

theorem wrap_fits {K : List Kind} {r : Nat} {A : Con K .star} (n : Nat)
    (h : A.Fits r) : (wrap n A).Fits r := by
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨ih, Fan.good K r⟩

theorem normal (n : Nat) : (badTerm n).Normal := by
  induction n with
  | zero => simp [badTerm, Fan.delta, Tm.Normal]
  | succ n ih => simp [badTerm, Tm.Normal, ih]

private theorem typing_step {K : List Kind} {r n : Nat}
    (h : Ranked r [] (badTerm n) (wrap (2*n+1) (Fan.name K))) :
    Ranked r [wrap (2*n+2) (Fan.name K)]
      (.ap (.var 0) (badTerm n)) (Fan.name K) := by
  have e : 2*n+2 = (2*n+1)+1 := by omega
  rw [e, wrap]
  exact .ap (.var rfl ⟨h.fits, Fan.good K r⟩)
    (by
      simpa only [badRen] using
        (h.rename
          (Δ := [.arr (wrap (2*n+1) (Fan.name K)) (Fan.name K)])
          id (by simp)))

theorem typing (n : Nat) (K : List Kind) (r : Nat) :
    Ranked r [] (badTerm n) (wrap (2*n+1) (Fan.name K)) := by
  induction n with
  | zero =>
      simpa [badTerm, wrap] using (Fan.duplicate K r)
  | succ n ih =>
      have e : 2*(n+1)+1 = (2*n+2)+1 := by omega
      rw [e, wrap]
      exact .lam (typing_step (h := ih) (n := n))
        (wrap_fits (2*n+2) (A := Fan.name K) (Fan.good K r))

theorem typingIn (n : Nat) (K : List Kind) (r : Nat) (Γ : OCtx K) :
    Ranked r Γ (badTerm n) (wrap (2*n+1) (Fan.name K)) := by
  simpa only [badRen] using
    (typing n K r).rename (Δ := Γ) id (by simp)

private theorem reduce_once (n : Nat) :
    Steps (.ap (badTerm (n+1)) (badTerm (n+1)))
      (.ap (badTerm (n+1)) (badTerm n)) := by
  simpa [badTerm, Tm.sub, Tm.first, badSub] using
    (Steps.beta (badTerm (n+1)) (.ap (.var 0) (badTerm n)))

private theorem reduce_twice (n : Nat) :
    Steps (.ap (badTerm (n+1)) (badTerm (n+1)))
      (.ap (badTerm n) (badTerm n)) := by
  apply (reduce_once n).trans
  simpa [badTerm, Tm.sub, Tm.first, badSub] using
    (Steps.beta (badTerm n) (.ap (.var 0) (badTerm n)))

theorem forbidden (n : Nat) {K : List Kind} {r : Nat} {T : Con K .star} :
    ¬ Ranked r [] (.ap (badTerm n) (badTerm n)) T := by
  induction n with
  | zero =>
      simpa [badTerm] using (Fan.noLoop (r := r) (K := K) (T := T))
  | succ n ih =>
      intro h
      exact ih ((reduce_twice n).ranked h)

end TLCA12.Offset.Rejoin
