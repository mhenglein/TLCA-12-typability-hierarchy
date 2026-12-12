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

/-- Outside the parameter, a single call of it and a lambda, the
invariant assigns bottom. Keep this information one binder deeper too. -/
def Plain (i : Nat) (m : Term) :=
  (∀ c, m ≠ .lam c) ∧ m ≠ .var i ∧ ¬ Once i m

def Out (i : Nat) (m : Term) (t : Ty) :=
  (Plain i m → t = bottom) ∧
  ∀ c, m = .lam c → ∃ s, t = .arr bottom s ∧ (Plain (i+1) c → s = bottom)

private def Typed (d : List Kind) (g : List Ty) (i : Nat) (chain : Ty → Prop) (m : Term) :=
  ∃ t, F1.HasType d g m t ∧ (Once i m → chain t) ∧
    Out i m t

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
    · refine ⟨fun good => ?_,by simp⟩
      exact if_neg (fun eq => good.2.1 (congrArg Term.var eq))
  | lam b ih =>
    have sub : Env d (bottom :: g) (i+1) p b := by
      rintro (_ | j) lt
      · exact .var rfl kb
      · have prev := env j (by simp only [freeWidth]; omega)
        simpa only [Nat.succ.injEq,rename] using typing_weaken_head prev bottom
    obtain ⟨_,typed,_,out⟩ := ih nf one args sub
    refine ⟨_,.lam kb typed,?_,fun good => (good.1 _ rfl).elim,?_⟩
    · rintro ⟨a,h⟩; cases h
    · intro c eq
      cases eq
      exact ⟨_,rfl,out.1⟩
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
      exact ⟨t,h,fun _ => c,fun good => (good.2.2 ⟨a,rfl⟩).elim,by simp⟩
    · have neu : ∀ c, f ≠ .lam c := by
        rintro c rfl
        change 1 + redexes (.lam c) + redexes a = 0 at nf
        omega
      obtain ⟨t,fn,_,forced⟩ := l (by omega) ofn afn left
      rw [forced.1 ⟨neu,eq,once ret⟩] at fn
      obtain ⟨q,val,_⟩ := arg
      refine ⟨bottom,.app (.inst fn (.arr (F1.Boundary.typing_is_proper val) kb)) val,?_,
        fun _ => rfl,by simp⟩
      rintro ⟨a',same⟩
      exact (eq (Term.app.inj same).1).elim

private theorem start (rule : Rule d p chain u) (kp : F1.HasKind d p .star)
    (ret : Returns v) (nf : redexes b = 0) (width : freeWidth b ≤ n+1)
    (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType d (context n) (.lam b) (.arr p t) ∧ Out 0 b t ∧ (Once 0 b → chain t) := by
  have env : Env d (p :: context n) 0 p b := by
    rintro (_ | j) lt
    · exact .var rfl kp
    · have jn : j < n := by omega
      exact .var (by simp [context,jn]) kb
  obtain ⟨t,ht,next,out⟩ := body rule ret b nf one args env
  exact ⟨t,.lam kp ht,out,next⟩

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

/-- The same input both returns a lambda and calls its parameter.
Every argument of x is headed by another variable, so ⊥ is available. -/
private theorem fixed_info (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all .star (.arr fixed t)) ∧ Out 0 b t ∧ (Once 0 b → t = .var 0) := by
  have rule : Rule [.star] fixed (fun t => t = .var 0) v := by
    rintro g i a fn ⟨q,val,_,force⟩ cond
    obtain ⟨ne,other,stop⟩ := cond act
    rw [force.1 ⟨ne,other,stop ret⟩] at val
    exact ⟨_,.app fn val,rfl⟩
  obtain ⟨t,h,out,next⟩ := start rule (.arr kb (.var rfl)) ret nf width lim lim
  exact ⟨t,.gen (by rw [ctx]; exact h),out,next⟩

theorem precise_fixed (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all .star (.arr fixed t)) ∧ Out 0 b t := by
  obtain ⟨t,h,out,_⟩ := fixed_info ret act nf width lim
  exact ⟨t,h,out⟩

theorem precise_fixed_root (ret : Returns v) (act : Active v)
    (nf : redexes (.app (.var 0) q) = 0) (width : freeWidth (.app (.var 0) q) ≤ n+1)
    (lim : Limits v 0 (.app (.var 0) q)) :
    F1.HasType [] (context n) (.lam (.app (.var 0) q)) (.all .star (.arr fixed (.var 0))) := by
  obtain ⟨t,h,_,next⟩ := fixed_info ret act nf width lim
  rw [next ⟨q,rfl⟩] at h
  exact h

theorem supply_fixed (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all .star (.arr fixed t)) := by
  obtain ⟨t,ht,_⟩ := precise_fixed ret act nf width lim
  exact ⟨t,ht⟩

private theorem flexible_rule (v : Term) : Rule [unary] flexible (fun _ => True) v := by
  rintro g i a fn ⟨q,val,_⟩ _
  exact ⟨.app (.var 0) q,.app (.inst fn (F1.Boundary.typing_is_proper val)) val,trivial⟩

/-- Keep the open derivation so a client can extend a chain of calls
before abstracting its unary constructor. -/
theorem flexible_term (ret : Returns v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [unary] (flexible :: context n) b t ∧ Out 0 b t := by
  have env : Env [unary] (flexible :: context n) 0 flexible b := by
    rintro (_|i) lt
    · exact .var rfl (.all (.arr (.var rfl) (.app (.var rfl) (.var rfl))))
    · exact .var (by simp [context,show i < n by omega]) kb
  obtain ⟨t,h,_,out⟩ := body (flexible_rule v) ret b nf lim lim env
  exact ⟨t,h,out⟩

/-- Every argument type works. The result can depend on that type. -/
theorem precise_flexible (ret : Returns v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.arr flexible t)) ∧ Out 0 b t := by
  have k : F1.HasKind [unary] flexible .star :=
    .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))
  obtain ⟨t,h,out⟩ := flexible_term ret nf width lim
  exact ⟨t,.gen (.lam k (by rw [ctx]; exact h)),out⟩

theorem supply_flexible (ret : Returns v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.arr flexible t)) := by
  obtain ⟨t,ht,_⟩ := precise_flexible ret nf width lim
  exact ⟨t,ht⟩

private def Chain (t : Ty) :=
  ∃ q, F1.HasKind [unary,unary] q .star ∧ t = .app (.var 1) q

private theorem mixed_rule (act : Active u) : Rule [unary,unary] mixed Chain u := by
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
    rw [force.1 ⟨ne,other,called⟩] at val
    exact next bottom kb (.inst val (.app (.var rfl) kb))

/-- Different inputs can impose the restrictions. The first call in
a chain gets F ⊥. Each successive call takes F A to F (G A). -/
private theorem mixed_info (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.all unary (.arr mixed t))) ∧ Out 0 b t ∧ (Once 0 b → Chain t) := by
  have k : F1.HasKind [unary,unary] mixed .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  obtain ⟨t,h,out,next⟩ := start (mixed_rule act) k ret nf width one args
  refine ⟨t,.gen (.gen ?_),out,next⟩
  rw [ctx,ctx]
  exact h

/-- Different inputs can impose the restrictions. The first call in
a chain gets F ⊥. Each successive call takes F A to F (G A). -/
theorem precise_mixed (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.all unary (.arr mixed t))) ∧ Out 0 b t := by
  obtain ⟨t,h,out,_⟩ := mixed_info ret act nf width one args
  exact ⟨t,h,out⟩

theorem precise_mixed_root (ret : Returns v) (act : Active u)
    (nf : redexes (.app (.var 0) q) = 0) (width : freeWidth (.app (.var 0) q) ≤ n+1)
    (one : Limits v 0 (.app (.var 0) q)) (args : Limits u 0 (.app (.var 0) q)) :
    ∃ t, F1.HasType [] (context n) (.lam (.app (.var 0) q))
      (.all unary (.all unary (.arr mixed (.app (.var 1) t)))) := by
  obtain ⟨t,h,_,next⟩ := mixed_info ret act nf width one args
  obtain ⟨s,_,rfl⟩ := next ⟨q,rfl⟩
  exact ⟨s,h⟩

theorem precise_mixed_under (ret : Returns v) (act : Active u) (nf : redexes (.lam c) = 0)
    (width : freeWidth (.lam c) ≤ n+1) (one : Limits v 1 c) (args : Limits u 1 c)
    (once : Once 1 c) :
    ∃ t, F1.HasType [] (context n) (.lam (.lam c))
      (.all unary (.all unary (.arr mixed (.arr bottom (.app (.var 1) t))))) := by
  have km : F1.HasKind [unary,unary] mixed .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  have env : Env [unary,unary] (bottom :: mixed :: context n) 1 mixed c := by
    rintro (_|_|j) lt
    · exact .var rfl kb
    · exact .var rfl km
    · have jn : j < n := by simp only [freeWidth] at width; omega
      exact .var (by simp [context,jn]) kb
  obtain ⟨_,ht,next,_⟩ := body (mixed_rule act) ret c nf one args env
  obtain ⟨s,_,rfl⟩ := next once
  refine ⟨s,.gen (.gen (.lam km (.lam kb ?_)))⟩
  rw [ctx,ctx]
  exact ht

theorem supply_mixed (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b) (.all unary (.all unary (.arr mixed t))) := by
  obtain ⟨t,ht,_⟩ := precise_mixed ret act nf width one args
  exact ⟨t,ht⟩

/-- If one image is both active and returning, all x-arguments have
type bottom. Each can therefore take any chosen domain A. This frees
both sides of the argument arrow for a call on the declaration itself. -/
theorem generalized_fixed (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ r, F1.HasType [] (context n) (.lam b)
      (.all .star (.all .star (.arr (.arr (.var 1) (.var 0)) r))) ∧ Out 0 b r ∧
      (Once 0 b → r = .var 0) := by
  have rule : Rule [.star,.star] (.arr (.var 1) (.var 0)) (fun t => t = .var 0) v := by
    rintro g i a fn ⟨q,val,_,force⟩ cond
    obtain ⟨ne,other,stop⟩ := cond act
    rw [force.1 ⟨ne,other,stop ret⟩] at val
    exact ⟨_,.app fn (.inst val (.var rfl)),rfl⟩
  obtain ⟨t,h,out,next⟩ := start rule (.arr (.var rfl) (.var rfl)) ret nf width lim lim
  refine ⟨t,.gen (.gen ?_),out,next⟩
  rw [ctx,ctx]
  exact h

/-- With separate returning and active witnesses, each argument of
x has type bottom or is the result of another direct call. A client
can choose how to index this chain. -/
theorem chains (chain : Ty → Prop) (kp : F1.HasKind d p .star)
    (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b)
    (step : ∀ {g i a}, F1.HasType d g (.var i) p →
      (F1.HasType d g a bottom ∨ ∃ t, F1.HasType d g a t ∧ chain t) →
      ∃ t, F1.HasType d g (.app (.var i) a) t ∧ chain t) :
    ∃ t, F1.HasType d (p :: context n) b t ∧ (Once 0 b → chain t) ∧ Out 0 b t := by
  have rule : Rule d p chain u := by
    rintro g i a fn ⟨q,val,prev,out⟩ cond
    apply step fn
    by_cases called : Once i a
    · exact .inr ⟨_,val,prev called⟩
    · obtain ⟨ne,other,_⟩ := cond act
      rw [out.1 ⟨ne,other,called⟩] at val
      exact .inl val
  have env : Env d (p :: context n) 0 p b := by
    rintro (_|i) lt
    · exact .var rfl kp
    · exact .var (by simp [context,show i < n by omega]) kb
  exact body rule ret b nf one args env

end FrontierResearch.Lowering.BatchBody
