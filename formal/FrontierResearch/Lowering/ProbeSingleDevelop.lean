import FrontierResearch.Lowering.ProbeSingleLocal
import FrontierResearch.Lowering.NormalHead

/-! Follow normal results through a development. A neutral result may be
the original parameter itself, which cannot supply every proper type.
It suffices that it can accept any first argument and return bottom. -/
namespace FrontierResearch.Lowering.ProbeSingleDevelop

open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open ProbeSingleStep ProbePadding ProbeSingleLoss
open NormalHead (Develop)

private abbrev P := ProbeSingle.param .star
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem kp : F1.HasKind d P .star := .all (.arr (.var rfl) kb)

private def push (a : Term) (s : Nat → Term) : Nat → Term
  | 0 => a
  | i+1 => s i

private def NonLam (v : Term) := ∀ a, v ≠ .lam a
private def Ready (g : List Ty) (m v : Term) :=
  ∃ t, F1.HasType [] g m t ∧ (NonLam v → t = bottom ∨ t = P)

private def Env (g : List Ty) (s : Nat → Term) (m : Term) :=
  ∀ i, i < freeWidth m → Ready g (.var i) (s i)

private theorem atZero (h : F1.HasKind [] t .star)
    (use : NonLam v → t = bottom ∨ t = P) : Ready (t :: g) (.var 0) v :=
  ⟨_,.var rfl h,use⟩

private theorem combine (l : Ready g f F) (r : Ready g u U)
    (ne : NonLam F) : Ready g (.app f u) (.app F U) := by
  obtain ⟨a,fn,rule⟩ := l
  obtain ⟨t,arg,_⟩ := r
  have kt := F1.Boundary.typing_is_proper arg
  refine ⟨bottom, .app ?_ arg,fun _ => .inl rfl⟩
  rcases rule ne with rfl | rfl
  · exact .inst fn (.arr kt kb)
  · exact .inst fn kt

private theorem weaken (h : Ready g (.var i) t) (a : Ty) (r : Nat → Nat) :
    Ready (a :: g) (.var (i+1)) (rename r t) := by
  obtain ⟨x,typed,use⟩ := h
  refine ⟨x,typing_weaken_head typed a,fun ne => use ?_⟩
  rintro u rfl
  exact ne _ rfl

private theorem under (outer : Env g s (.lam b)) :
    Env (bottom :: g) (Subject.lift s) b := by
  intro i lt
  cases i with
  | zero => exact atZero kb (fun _ => .inl rfl)
  | succ i => exact weaken (outer i (by simp only [freeWidth]; omega)) _ _

private theorem join (arg : Ready g u U) (outer : Env g s (.app (.lam b) u))
    (body : ∀ {a}, Env (a :: g) (push U s) b → Ready (a :: g) b B) :
    Ready g (.app (.lam b) u) B := by
  obtain ⟨a,h,can⟩ := arg
  have ka := F1.Boundary.typing_is_proper h
  obtain ⟨t,typed,use⟩ := body (a := a) (by
    intro i lt
    cases i with
    | zero => exact atZero ka can
    | succ i =>
      obtain ⟨x,old,ok⟩ := outer i (by simp only [freeWidth]; omega)
      exact ⟨x,typing_weaken_head old a,ok⟩)
  exact ⟨t,.app (.lam ka typed) h,use⟩

private theorem left (e : Env g s (.app f u)) : Env g s f :=
  fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
private theorem right (e : Env g s (.app f u)) : Env g s u :=
  fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))

private theorem parts (h : redexes (.app f u) = 0) :
    redexes f = 0 ∧ redexes u = 0 ∧ NonLam f := by
  unfold redexes at h
  refine ⟨by omega,by omega,?_⟩
  rintro a rfl
  change 1 + redexes (.lam a) + redexes u = 0 at h
  omega

private theorem used (m : Term) (nf : redexes (Subject.subst s m) = 0)
    (hit : 0 < occurrences i m) : redexes (s i) = 0 := by
  induction m generalizing s i with
  | var j =>
    by_cases e : i = j
    · subst j; exact nf
    · simp [occurrences,e] at hit
  | lam m ih =>
    have h := ih (s := Subject.lift s) (i := i+1) nf hit
    simpa [Subject.lift,VariableSpine.redexes_rename] using h
  | app f u l r =>
    obtain ⟨a,b,_⟩ := parts nf
    change 0 < occurrences i f + occurrences i u at hit
    by_cases yes : 0 < occurrences i f
    · exact l a yes
    exact r b (by omega)

private theorem replay (dev : Develop m M) (nf : redexes (Subject.subst s M) = 0)
    (env : Env g s m) : Ready g m (Subject.subst s M) := by
  induction dev generalizing g s with
  | var i => exact env i (Nat.lt_succ_self _)
  | lam _ ih =>
    obtain ⟨_,body,_⟩ := ih nf (under env)
    exact ⟨_,.lam kb body,fun ne => (ne _ rfl).elim⟩
  | app _ _ l r =>
    obtain ⟨a,b,ne⟩ := parts nf
    exact combine (l a (left env)) (r b (right env)) ne
  | @beta b B u U _ _ pos l r =>
    have eq : Subject.subst s (inst B U) = Subject.subst (push (Subject.subst s U) s) B := by
      rw [inst, TermCandidates.subst_subst]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq] at nf ⊢
    have nu : redexes (Subject.subst s U) = 0 := used B nf pos
    exact join (r nu (right env)) env (fun e => l nf e)

private theorem unchanged (dev : Develop m n) (nf : redexes n = 0)
    (env : Env g Term.var m) : Ready g m n := by
  have eq : Subject.subst Term.var n = n :=
    (VariableSpine.subst_vars n id).trans (rename_id n)
  rw [← eq]
  exact replay dev (by rw [eq]; exact nf) env

/-- A single step may also erase its operand. Keep its normality premise
explicit, since no surviving copy would justify it. -/
private theorem contraction (e : Hit b v m n) (nv : redexes v = 0)
    (nf : redexes n = 0) (env : Env g Term.var m) : Ready g m n := by
  induction e generalizing g with
  | beta =>
    have arg := unchanged (.refl _) nv (right env)
    apply join arg env
    intro a inside
    exact replay (.refl b) nf inside
  | lam _ ih =>
    have eq : Subject.lift Term.var = Term.var := by funext i; cases i <;> rfl
    have below := under env
    rw [eq] at below
    obtain ⟨_,body,_⟩ := ih nf below
    exact ⟨_,.lam kb body,fun ne => (ne _ rfl).elim⟩
  | left _ ih =>
    obtain ⟨a,c,ne⟩ := parts nf
    exact combine (ih a (left env)) (unchanged (.refl _) c (right env)) ne
  | right _ ih =>
    obtain ⟨a,c,ne⟩ := parts nf
    exact combine (unchanged (.refl _) a (left env)) (ih c (right env)) ne

private theorem start (scope : freeWidth (.lam b) = 0) : Env [P] Term.var b := by
  intro i lt
  have eq : i = 0 := by simp only [freeWidth] at scope; omega
  subst i
  exact atZero kp (fun _ => .inr rfl)

private theorem finish (h : Ready [P] b n) : Fits [.star] [] [] (.lam b) := by
  obtain ⟨t,typed,_⟩ := h
  have old := F1.HasType.lam kp typed
  have outer := VacuousPrefix.add [.star] ⟨inferInstance,trivial⟩ old
  exact ⟨_,outer,P,t.rename Nat.succ,.refl,_,_,.refl⟩

/-- Parallel development with each contracted variable still used in the
developed body. No initial typing of the program is assumed. -/
theorem parallel (scope : freeWidth (.lam b) = 0) (dev : Develop b n)
    (nf : redexes n = 0) : Fits [.star] [] [] (.lam b) :=
  finish (unchanged dev nf (start scope))

/-- An innermost contraction to normal form suffices even at zero uses.
Only the operand, not the body of the selected redex, needs a normality
premise in addition to the normality of the whole reduct. -/
theorem single (scope : freeWidth (.lam b) = 0) (e : Hit x v b n)
    (nv : redexes v = 0) (nf : redexes n = 0) : Fits [.star] [] [] (.lam b) :=
  finish (contraction e nv nf (start scope))

theorem further (bad : Last (.lam b)) (e : Hit x v (.lam b) n)
    (nv : redexes v = 0) : 0 < redexes n := by
  obtain ⟨_,ht,_⟩ := bad.wide
  have scope := Nat.eq_zero_of_le_zero (source_scope (F1.Embedding.hasType_embed ht))
  cases e with
  | lam step =>
    apply Nat.pos_of_ne_zero
    intro nf
    exact bad.fails ⟨.star,inferInstance,single scope step nv nf⟩

theorem no_parallel (bad : Last (.lam b)) (dev : Develop b n) : 0 < redexes n := by
  obtain ⟨_,ht,_⟩ := bad.wide
  have scope := Nat.eq_zero_of_le_zero (source_scope (F1.Embedding.hasType_embed ht))
  apply Nat.pos_of_ne_zero
  intro nf
  exact bad.fails ⟨.star,inferInstance,parallel scope dev nf⟩

private abbrev allBot (k : Nat) := List.replicate k bottom

private theorem base (bound : freeWidth m ≤ k) : Env (allBot k) Term.var m := by
  intro i lt
  have slot : (allBot k)[i]? = some bottom := by
    simp [allBot,Nat.lt_of_lt_of_le lt bound]
  exact ⟨_,.var slot kb,fun _ => .inl rfl⟩

/-- Normality of the surrounding reduct lets us choose all its
variable declarations at bottom, including local lambda parameters.
Only the erased argument needs an independent typing. -/
private theorem erased (e : Hit b v m n) (zero : occurrences 0 b = 0)
    (arg : F1.Typable v) (nf : redexes n = 0)
    (old : freeWidth m ≤ k) (now : freeWidth n ≤ k) : Ready (allBot k) m n := by
  induction e generalizing k with
  | beta =>
    obtain ⟨t,ht,ok⟩ := unchanged (.refl _) nf (base now)
    obtain ⟨a,ha⟩ := CriticalHead.common_context arg (Nat.max_le.mp old).2
    have sub : F1.HasType [] (allBot k) (Subject.subst (LinearExpansion.eraseSub 0 v) b) t := by
      simpa [inst,LinearExpansion.eraseSub_zero] using ht
    have body := PolymorphicExpansion.unused sub zero a
    exact ⟨t,.app (.lam (F1.Boundary.typing_is_proper ha) body) ha,ok⟩
  | lam e ih =>
    simp only [freeWidth] at old now
    obtain ⟨t,ht,_⟩ := ih (k := k+1) nf (by omega) (by omega)
    rw [allBot,List.replicate_succ] at ht
    exact ⟨_,.lam kb ht,fun ne => (ne _ rfl).elim⟩
  | left _ ih =>
    obtain ⟨l,r,ne⟩ := parts nf
    have a := ih l (Nat.max_le.mp old).1 (Nat.max_le.mp now).1
    exact combine a (unchanged (.refl _) r (right (base now))) ne
  | right _ ih =>
    obtain ⟨l,r,ne⟩ := parts nf
    have a := ih r (Nat.max_le.mp old).2 (Nat.max_le.mp now).2
    exact combine (unchanged (.refl _) l (left (base now))) a ne

/-- With a normal result of a single contraction anywhere, typability
of the original is equivalent to typability of that operand alone. -/
theorem normal_iff (e : Hit b v m n) (nf : redexes n = 0) :
    F1.Typable m ↔ F1.Typable v := by
  refine ⟨SmallestWitness.first_descendant e.descendant,?_⟩
  intro arg
  let k := max (freeWidth m) (freeWidth n)
  have old : freeWidth m ≤ k := Nat.le_max_left ..
  have now : freeWidth n ≤ k := Nat.le_max_right ..
  have ready : Ready (allBot k) m n := by
    by_cases zero : occurrences 0 b = 0
    · exact erased e zero arg nf old now
    have normalArg : redexes v = 0 := by
      have root : redexes (inst b v) = 0 := by
        clear old now
        induction e with
        | beta => exact nf
        | lam _ ih => exact ih nf
        | left _ ih => exact ih (parts nf).1
        | right _ ih => exact ih (parts nf).2.1
      exact used b (s := Subject.one v) root (Nat.pos_of_ne_zero zero)
    exact contraction e normalArg nf (base old)
  obtain ⟨_,ht,_⟩ := ready
  refine ⟨[],allBot k,_,trivial,?_,ht⟩
  intro t mem
  rw [(List.mem_replicate.mp mem).2]
  exact kb

/-- Every immediate beta reduct of a critical TLCA term is nonnormal.
The operand need not be normal and may use enclosing parameters. -/
theorem critical (h : CriticalHead.Critical m) (step : Step m n) :
    0 < redexes n := by
  have factor : ∃ b v, Hit b v m n := by
    clear h
    induction step with
    | beta => exact ⟨_,_,.beta⟩
    | lam _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.lam e⟩
    | left _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.left e⟩
    | right _ ih => obtain ⟨_,_,e⟩ := ih; exact ⟨_,_,.right e⟩
  obtain ⟨b,v,e⟩ := factor
  obtain ⟨u,child,path⟩ := e.inside
  exact Nat.pos_of_ne_zero fun nf => h.fails ((normal_iff e nf).mpr (h.subterm child path))

end FrontierResearch.Lowering.ProbeSingleDevelop
