import FrontierResearch.Lowering.BatchSpec

/-! Type a normal operator once a returning input rules out a second
argument at every call of x. The invariant tracks a result type only
when such a call can itself be the next argument of x. -/
namespace FrontierResearch.Lowering.BatchBody
open BatchSpec
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open CriticalPositiveCall (declaration)
open SubjectPreservation

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private def Typed (d : List Kind) (g : List Ty) (i : Nat) (chain : Ty → Prop) (m : Term) :=
  ∃ t, F1.HasType d g m t ∧ (Once i m → chain t) ∧
    ((∀ c, m ≠ .lam c) → m ≠ .var i → ¬ Once i m → t = bottom)

private def Rule (d : List Kind) (p : Ty) (chain : Ty → Prop) (u : Term) :=
  ∀ {g i a}, F1.HasType d g (.var i) p → Typed d g i chain a →
    (Active u → (∀ c, a ≠ .lam c) ∧ a ≠ .var i ∧ (Returns u → ¬ Once i a)) →
      ∃ t, F1.HasType d g (.app (.var i) a) t ∧ chain t

private def Env (d : List Kind) (g : List Ty) (i : Nat) (p : Ty) (m : Term) :=
  ∀ j, j < freeWidth m → F1.HasType d g (.var j) (if j = i then p else bottom)

private theorem body (rule : Rule d p chain u) (ret : Returns v) (m : Term)
    (nf : redexes m = 0) (one : Limits v i m) (args : Limits u i m)
    (env : Env d g i p m) : Typed d g i chain m := by
  induction m generalizing i g with
  | var j =>
    refine ⟨_,env j (Nat.lt_succ_self j),?_,?_⟩
    · rintro ⟨a,h⟩; cases h
    · intro _ diff _
      exact if_neg (fun eq => diff (congrArg Term.var eq))
  | lam b ih =>
    have sub : Env d (bottom :: g) (i+1) p b := by
      rintro (_ | j) lt
      · exact .var rfl kb
      · have prev := env j (by simp only [freeWidth]; omega)
        simpa only [Nat.succ.injEq,rename] using typing_weaken_head prev bottom
    obtain ⟨_,typed,_⟩ := ih nf one args sub
    refine ⟨_,.lam kb typed,?_,fun ne => (ne _ rfl).elim⟩
    rintro ⟨a,h⟩; cases h
  | app f a l r =>
    unfold redexes at nf
    obtain ⟨ofn,oa,once,_⟩ := one
    obtain ⟨afn,aa,_,call⟩ := args
    have left : Env d g i p f := fun j h => env j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
    have arg := r (by omega) oa aa (g := g)
      (fun j h => env j (Nat.lt_of_lt_of_le h (Nat.le_max_right ..)))
    by_cases eq : f = .var i
    · subst f
      have fn := left i (Nat.lt_succ_self i)
      rw [if_pos rfl] at fn
      obtain ⟨t,h,c⟩ := rule fn arg (call rfl)
      exact ⟨t,h,fun _ => c,fun _ _ no => (no ⟨a,rfl⟩).elim⟩
    · have neu : ∀ c, f ≠ .lam c := by
        rintro c rfl
        change 1 + redexes (.lam c) + redexes a = 0 at nf
        omega
      obtain ⟨t,fn,_,forced⟩ := l (by omega) ofn afn left
      rw [forced neu eq (once ret)] at fn
      obtain ⟨q,val,_⟩ := arg
      refine ⟨bottom,.app (.inst fn (.arr (F1.Boundary.typing_is_proper val) kb)) val,?_,
        fun _ _ _ => rfl⟩
      rintro ⟨a',same⟩
      exact (eq (Term.app.inj same).1).elim

private theorem start (rule : Rule d p chain u) (kp : F1.HasKind d p .star)
    (ret : Returns v) (nf : redexes b = 0) (width : freeWidth b ≤ n+1)
    (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType d (context n) (.lam b) (.arr p t) := by
  have env : Env d (p :: context n) 0 p b := by
    rintro (_ | j) lt
    · exact .var rfl kp
    · have jn : j < n := by omega
      exact .var (by simp [context,jn]) kb
  obtain ⟨t,ht,_⟩ := body rule ret b nf one args env
  exact ⟨t,.lam kp ht⟩

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

/-- The same input both returns a lambda and calls its parameter.
Every argument of x is headed by another variable, so ⊥ is available. -/
theorem supply_fixed (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all .star (.arr fixed t)) := by
  have rule : Rule [.star] fixed (fun _ => True) v := by
    rintro g i a fn ⟨q,val,_,force⟩ cond
    obtain ⟨ne,other,stop⟩ := cond act
    rw [force ne other (stop ret)] at val
    exact ⟨_,.app fn val,trivial⟩
  obtain ⟨t,h⟩ := start rule (.arr kb (.var rfl)) ret nf width lim lim
  exact ⟨t,.gen (by rw [ctx]; exact h)⟩

/-- Every argument type works. The result can depend on that type. -/
theorem supply_flexible (ret : Returns v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.arr flexible t)) := by
  have rule : Rule [unary] flexible (fun _ => True) v := by
    rintro g i a fn ⟨q,val,_⟩ _
    exact ⟨.app (.var 0) q,.app (.inst fn (F1.Boundary.typing_is_proper val)) val,trivial⟩
  have k : F1.HasKind [unary] flexible .star :=
    .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))
  obtain ⟨t,h⟩ := start rule k ret nf width lim lim
  exact ⟨t,.gen (by rw [ctx]; exact h)⟩

private def Chain (t : Ty) :=
  ∃ q, F1.HasKind [unary,unary] q .star ∧ t = .app (.var 1) q

/-- Different inputs can impose the restrictions. The first call in
a chain gets F ⊥. Each successive call takes F A to F (G A). -/
theorem supply_mixed (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.all unary (.arr mixed t))) := by
  have rule : Rule [unary,unary] mixed Chain u := by
    rintro g i a fn ⟨q,val,prev,force⟩ cond
    have next : ∀ r, F1.HasKind [unary,unary] r .star →
        F1.HasType [unary,unary] g a (.app (.var 1) r) →
        ∃ t, F1.HasType [unary,unary] g (.app (.var i) a) t ∧ Chain t := by
      intro r kr hr
      exact ⟨.app (.var 1) (.app (.var 0) r),.app (.inst fn kr) hr,
        _,.app (.var rfl) kr,rfl⟩
    by_cases called : Once i a
    · obtain ⟨r,kr,rfl⟩ := prev called
      exact next r kr val
    · obtain ⟨ne,other,_⟩ := cond act
      rw [force ne other called] at val
      exact next bottom kb (.inst val (.app (.var rfl) kb))
  have k : F1.HasKind [unary,unary] mixed .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  obtain ⟨t,h⟩ := start rule k ret nf width one args
  refine ⟨t,.gen (.gen ?_)⟩
  rw [ctx,ctx]
  exact h

end FrontierResearch.Lowering.BatchBody
