import TLCA12.MismatchCriterion
import TLCA12.FoldLet

/-! Test a whole program at the comparison instead of the identity.
The auxiliary term binds the first result exactly once before using it.
Compare MismatchDouble for the special case of a variable use. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Scheme Mismatch

variable {X : Type} {D : Alphabet X} {u v : List X} {r i : Nat}
  {m n : Tm}

def Fits (D : Alphabet X) (r : Nat) (u v : List X) (m n : Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (A B : Con K .star),
    B.Fits r ∧ Ranked r [B] m A ∧ Ranked r [S.run u A] n (S.run v B)

theorem variable_iff : Fits D r u v m (.var 0) ↔ Sol D r u v m := sol_iff.symm

/-- Only the argument variable is in scope in n. Keep out-of-scope
indices out of scope even in the presence of two extra binders. -/
def skipTwo : Nat → Nat
  | 0 => 0
  | k+1 => k+3

def term (m n : Tm) := Tm.ap (.lam (.lam (.ap (.var 1)
  (.ap (.lam (n.ren skipTwo)) (.ap (.var 1) (.var 0)))))) (.lam m)

theorem encode (h : Fits D r u v m n) : Ordinary r 0 (term m n) := by
  obtain ⟨K,S,A,B,b,body,edge⟩ := h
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
  have first := Ranked.ap (call u) x
  have prepared : Ranked r (S.run u A :: Γ) (n.ren skipTwo) (S.run v B) :=
    edge.rename skipTwo (by
      intro j T hj
      cases j with
      | zero => exact hj
      | succ k => simp at hj)
  have chain := Ranked.ap (call v) (.ap (.lam prepared first.fits) first)
  exact ⟨K,[],_,rfl,.ap (.lam (.lam chain x.fits) (c.ren _)) (hc.ren (fromEmpty K))⟩

theorem recover (h : Ordinary 1 0 (term m n)) :
    ∃ A B : Con [Flag] .star, B.Fits 1 ∧ Ranked 1 [B] m A ∧
      Ranked 1 [A.openAt (left [])] n (B.openAt (right [])) := by
  obtain ⟨_,typed⟩ := inputs h
  obtain ⟨_,_,d,f⟩ := typed.inv_ap
  obtain ⟨_,_,call⟩ := d.inv_lam.body.forget
  obtain ⟨W,ρ,P,Q,p,dom,rng,g⟩ := templates f.body
  obtain ⟨t,ht,arg⟩ := call.arg (i := 1) rfl dom p
  obtain ⟨T,fz,edge⟩ := Fold.split arg
  obtain ⟨A,B,b,body,give,take⟩ := inner (Selector.links p g) fz rfl rng ht
  have middle : Ranked 1 [T] n (P.sub t) := by
    refine Ranked.unrename skipTwo edge ?_
    intro i U e
    cases i with
    | zero => exact e
    | succ j => simp [skipTwo] at e
  exact ⟨A,B,b,body,useAt take (changeInput give middle)⟩

theorem decode [DecidableEq X] (inc : ¬ Compatible D u v) (hr : 1 ≤ r)
    (h : Ordinary i 0 (term m n)) : Fits D r u v m n := by
  obtain ⟨_,_,_,len,g⟩ := h
  obtain ⟨A,B,b,body,e⟩ := recover (descend ⟨_,_,_,len,g.omega⟩ (Nat.le_refl 1))
  obtain ⟨V,S,U,fit,a,d⟩ := realizeTwo inc (j := Flag)
    (show Flag.order ≤ r from hr) ((leftFit []).mono hr) ((rightFit []).mono hr)
  have ok := singletonFit fit
  refine ⟨V,S,A.sub (singleton U),B.sub (singleton U),(b.mono hr).sub ok,
    (body.mono hr).sub _ ok,?_⟩
  rw [specialize a,specialize d]
  exact (e.mono hr).ren (fromEmpty V)

theorem exact_order [DecidableEq X] (inc : ¬ Compatible D u v) (hr : 1 ≤ r) :
    Fits D r u v m n ↔ Ordinary r 0 (term m n) :=
  ⟨encode,decode inc hr⟩

theorem transport {Y : Type} [DecidableEq Y] {E : Alphabet Y} {a b : List Y}
    (inc : ¬ Compatible E a b) (hr : 1 ≤ r)
    (h : Fits D i u v m n) : Fits E r a b m n :=
  decode inc hr (encode h)

end TLCA12.Offset.Adapter
