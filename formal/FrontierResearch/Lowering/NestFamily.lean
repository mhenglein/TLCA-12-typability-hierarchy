import FrontierResearch.Lowering.NestLink
import FrontierResearch.Lowering.NestUse

namespace FrontierResearch.Lowering.NestFamily
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)

open NestUse (Separate)
open BatchBody (Plain)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/- In λx.λy.c the first call produces a function of y. If y is never
called, give y a fresh type. A bare y at the start of an x-chain may
instead need the first index F A. -/
private def Typed (d : List Kind) (g : List Ty) (x y : Nat) (q : Ty)
    (chain : Ty → Prop) (m : Term) :=
  ∃ t, F1.HasType d g m t ∧ (m = .var y → t = q) ∧
    (Once x m → chain t) ∧ (Plain x m → m ≠ .var y → t = bottom)

private def Rule (d : List Kind) (p q : Ty) (chain : Ty → Prop)
    (u : Term) (split : Prop) :=
  ∀ {g x y a}, F1.HasType d g (.var x) p → Typed d g x y q chain a →
    (Active u → (∀ c, a ≠ .lam c) ∧ a ≠ .var x ∧ (Returns u → ¬ Once x a)) →
    (split → a ≠ .var y) →
      ∃ t, F1.HasType d g (.app (.var x) a) t ∧ chain t

private def Env (d : List Kind) (g : List Ty) (x y : Nat) (p q : Ty) (m : Term) :=
  ∀ i, i < freeWidth m →
    F1.HasType d g (.var i) (if i = x then p else if i = y then q else bottom)

private theorem body (rule : Rule d p q chain u split) (ret : Returns v) (m : Term)
    (nf : redexes m = 0) (one : Limits v x m) (args : Limits u x m)
    (pass : calls y m = false) (sep : split → Separate x y m) (diff : y ≠ x)
    (env : Env d g x y p q m) : Typed d g x y q chain m := by
  induction m generalizing x y g with
  | var j =>
    refine ⟨_,env j (Nat.lt_succ_self j),?_,?_,?_⟩
    · intro eq
      cases eq
      simp [diff]
    · rintro ⟨a,h⟩; cases h
    · intro plain ny
      simp [show j ≠ x from fun e => plain.2.1 (congrArg Term.var e),
        show j ≠ y from fun e => ny (congrArg Term.var e)]
  | lam b ih =>
    have sub : Env d (bottom :: g) (x+1) (y+1) p q b := by
      rintro (_ | j) lt
      · exact .var rfl kb
      · have prev := env j (by simp only [freeWidth]; omega)
        simpa only [Nat.succ.injEq,rename] using SubjectPreservation.typing_weaken_head prev bottom
    obtain ⟨_,typed,_⟩ := ih nf one args pass sep (by omega) sub
    refine ⟨_,.lam kb typed,by simp,?_,fun h => (h.1 _ rfl).elim⟩
    rintro ⟨a,h⟩; cases h
  | app f a l r =>
    unfold redexes at nf
    simp only [calls,Bool.or_eq_false_iff,decide_eq_false_iff_not] at pass
    obtain ⟨ofn,oa,once,_⟩ := one
    obtain ⟨afn,aa,_,call⟩ := args
    have left : Env d g x y p q f := fun j h => env j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
    have arg := r (by omega) oa aa pass.2 (fun s => (sep s).2.1) diff (g := g)
      (fun j h => env j (Nat.lt_of_lt_of_le h (Nat.le_max_right ..)))
    by_cases eq : f = .var x
    · subst f
      have fn := left x (Nat.lt_succ_self x)
      rw [if_pos rfl] at fn
      obtain ⟨t,h,c⟩ := rule fn arg (call rfl) (fun s => (sep s).2.2 rfl)
      exact ⟨t,h,by simp,fun _ => c,fun pl => (pl.2.2 ⟨a,rfl⟩).elim⟩
    · have neu : ∀ c, f ≠ .lam c := by
        rintro c rfl
        change 1 + redexes (.lam c) + redexes a = 0 at nf
        omega
      obtain ⟨t,fn,_,_,forced⟩ := l (by omega) ofn afn pass.1.2 (fun s => (sep s).1) diff left
      rw [forced ⟨neu,eq,once ret⟩ pass.1.1] at fn
      obtain ⟨_,val,_⟩ := arg
      refine ⟨bottom,.app (.inst fn (.arr (F1.Boundary.typing_is_proper val) kb)) val,
        by simp,?_,fun _ _ => rfl⟩
      rintro ⟨a',same⟩
      exact (eq (Term.app.inj same).1).elim

private theorem start (rule : Rule (.star :: d) (p.rename Nat.succ) q chain u split)
    (kp : F1.HasKind d p .star) (kq : F1.HasKind (.star :: d) q .star)
    (ret : Returns v) (nf : redexes c = 0) (width : freeWidth c ≤ n+2)
    (one : Limits v 1 c) (args : Limits u 1 c) (pass : calls 0 c = false)
    (sep : split → Separate 1 0 c) :
    ∃ t, F1.HasType d (context n) (.lam (.lam c)) (.arr p (.all .star (.arr q t))) ∧
        (Once 1 c → chain t) ∧ (Plain 1 c → c ≠ .var 0 → t = bottom) := by
  have env : Env (.star :: d) (q :: p.rename Nat.succ :: context n)
      1 0 (p.rename Nat.succ) q c := by
    rintro (_ | _ | j) lt
    · exact .var rfl kq
    · exact .var rfl (F1.Boundary.kind_rename kp (fun {_ _} h => h))
    · have jn : j < n := by omega
      exact .var (by simp [context,jn]) kb
  obtain ⟨t,ht,_,next,force⟩ := body rule ret c nf one args pass sep (by decide) env
  refine ⟨t,.lam kp (.gen (.lam kq ?_)),next,force⟩
  simpa [context,bottom,Ty.rename,upRen] using ht

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

theorem flexible_result (ret : Returns v) (nf : redexes c = 0) (width : freeWidth c ≤ n+2)
    (one : Limits v 1 c) (pass : calls 0 c = false) :
    ∃ t, F1.HasType [] (context n) (.lam (.lam c))
      (.all unary (.arr flexible (.all .star (.arr (.var 0) t)))) := by
  have rule : Rule [.star,unary] (flexible.rename Nat.succ) (.var 0)
      (fun _ => True) v False := by
    rintro g x y a fn ⟨q,val,_⟩ _ _
    exact ⟨.app (.var 1) q,.app (.inst fn (F1.Boundary.typing_is_proper val)) val,trivial⟩
  have k : F1.HasKind [unary] flexible .star :=
    .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))
  obtain ⟨t,h,_⟩ := start rule k (.var rfl) ret nf width one one pass False.elim
  exact ⟨t,.gen (by rw [ctx]; exact h)⟩

private def Chain (t : Ty) :=
  ∃ r, F1.HasKind [.star,unary,unary] r .star ∧ t = .app (.var 2) r

private theorem mixed_rule (act : Active u) (seed : split ∨ Chain q) :
    Rule [.star,unary,unary] (mixed.rename Nat.succ) q Chain u split := by
  rintro g x y a fn ⟨t,val,bare,prev,force⟩ cond sep
  have next : ∀ r, F1.HasKind [.star,unary,unary] r .star →
      F1.HasType [.star,unary,unary] g a (.app (.var 2) r) →
      ∃ s, F1.HasType [.star,unary,unary] g (.app (.var x) a) s ∧ Chain s := by
    intro r kr hr
    exact ⟨.app (.var 2) (.app (.var 1) r),.app (.inst fn kr) hr,
      _,.app (.var rfl) kr,rfl⟩
  by_cases called : Once x a
  · obtain ⟨r,kr,rfl⟩ := prev called
    exact next r kr val
  by_cases param : a = .var y
  · rw [bare param] at val
    obtain ⟨r,kr,rfl⟩ := seed.resolve_left (fun split => sep split param)
    exact next r kr val
  obtain ⟨ne,other,_⟩ := cond act
  rw [force ⟨ne,other,called⟩ param] at val
  exact next bottom kb (.inst val (.app (.var rfl) kb))

/-- For a passive parameter, F can be the identity at every repeated
call. In this case there is no condition on the tail t. -/
theorem mixed_family (ret : Returns v) (act : Active u) (nf : redexes c = 0)
    (width : freeWidth c ≤ n+2) (one : Limits v 1 c) (args : Limits u 1 c)
    (pass : calls 0 c = false) :
    ∃ t, F1.HasType [] (context n) (.lam (.lam c)) (.all unary (.all unary
      (.arr mixed (.all .star (.arr (.app (.var 2) (.var 0)) t))))) ∧
        (Once 1 c → ∃ r, F1.HasKind [.star,unary,unary] r .star ∧ t = .app (.var 2) r) ∧
        (Plain 1 c → c ≠ .var 0 → t = bottom) := by
  have k : F1.HasKind [unary,unary] mixed .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  have rule : Rule [.star,unary,unary] (mixed.rename Nat.succ) (.app (.var 2) (.var 0)) Chain u False :=
    mixed_rule act (.inr ⟨.var 0,.var rfl,rfl⟩)
  obtain ⟨t,h,next,force⟩ := start rule k (.app (.var rfl) (.var rfl))
    ret nf width one args pass False.elim
  refine ⟨t,.gen (.gen ?_),next,force⟩
  rw [ctx,ctx]
  exact h

theorem mixed_result (ret : Returns v) (act : Active u) (nf : redexes c = 0)
    (hit : Active (.lam (.lam c))) (width : freeWidth c ≤ n+2)
    (one : Limits v 1 c) (args : Limits u 1 c) (pass : calls 0 c = false)
    (sep : ∀ a, c = .lam a → Separate 1 0 c) :
    ∃ r, F1.HasType [] (context n) (.lam (.lam c)) (.all unary (.all unary (.arr mixed r))) ∧
      NestLink.Link r := by
  have k : F1.HasKind [unary,unary] mixed .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  by_cases lambda : ∃ a, c = .lam a
  · obtain ⟨a,e⟩ := lambda
    have rule : Rule [.star,unary,unary] (mixed.rename Nat.succ) (.var 0) Chain u True :=
      mixed_rule act (.inl trivial)
    obtain ⟨t,h,_⟩ := start rule k (.var rfl) ret nf width one args pass (fun _ => sep a e)
    refine ⟨_,.gen (.gen ?_),.inr (.inr (.inl ⟨t,rfl⟩))⟩
    rw [ctx,ctx]
    exact h
  · obtain ⟨t,h,next,force⟩ := mixed_family ret act nf width one args pass
    refine ⟨_,h,.inr (.inr (.inr ⟨t,rfl,?_⟩))⟩
    by_cases call : Once 1 c
    · obtain ⟨r,_,e⟩ := next call
      exact .inr ⟨_,e⟩
    · exact .inl (force ⟨fun a e => lambda ⟨a,e⟩,by rintro rfl; exact hit rfl,call⟩
        (by rintro rfl; exact hit rfl))

end FrontierResearch.Lowering.NestFamily
