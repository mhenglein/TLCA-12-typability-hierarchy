import FrontierResearch.Lowering.RoundPairTyping

/-! Carry a declaration back through the first development. A redex
contracted in the second development can ask only for the first arrow
of a lambda that was already present when that development began. -/
namespace FrontierResearch.Lowering.RoundPair
open RoundPairTyping
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)
open CriticalDemands SubjectPreservation

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem call_map (m : Term) (r : Nat → Nat) (hit : calls i m = true) :
    calls (r i) (rename r m) = true := by
  induction m generalizing r i with
  | var => contradiction
  | lam b ih => exact ih (upRen r) (i := i+1) hit
  | app f u l a =>
    simp only [calls,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with (rfl | h) | h
    · simp [rename,calls]
    · simp [rename,calls,l r h]
    · simp [rename,calls,a r h]

private theorem unshift_good (h : Good (extendTypes bottom e) (rename Nat.succ m)) : Good e m := by
  exact ⟨by simpa [VariableSpine.redexes_rename] using h.1,
    fun i used => h.2 (i+1) (call_map _ _ used)⟩

private theorem unshift_head (h : Head (extendTypes bottom e) (rename Nat.succ m)) :
    Head e m := by cases m <;> exact h

/-- Each inserted image that occurs in a good result is good itself.
Each inserted operator is allowed at the head of an application. -/
private theorem scan (c : Term) (h : Good e (subst s c)) :
    redexes c = 0 ∧ (∀ i, 0 < occurrences i c → Good e (s i)) ∧
      ∀ i, calls i c = true → Head e (s i) := by
  induction c generalizing e s with
  | var j =>
    refine ⟨rfl,?_,by simp [calls]⟩
    intro i pos
    by_cases eq : i = j
    · subst j; exact h
    simp [occurrences,eq] at pos
  | lam b ih =>
    obtain ⟨nb,safe,ok⟩ := ih (s := lift s) (good_lam h)
    exact ⟨nb,fun i use => unshift_good (safe (i+1) use),
      fun i use => unshift_head (ok (i+1) use)⟩
  | app f u l a =>
    obtain ⟨hf,hu,head⟩ := good_app h
    obtain ⟨nf,sf,ofn⟩ := l hf
    obtain ⟨nu,su,oa⟩ := a hu
    refine ⟨?_,?_,?_⟩
    · cases f with
      | lam => contradiction
      | var | app => unfold redexes; rw [nf,nu]; rfl
    · intro i pos
      change 0 < occurrences i f + occurrences i u at pos
      by_cases yes : 0 < occurrences i f
      · exact sf i yes
      · exact su i (by omega)
    · intro i use
      simp only [calls,Bool.or_eq_true,decide_eq_true_eq] at use
      rcases use with (rfl | call) | call
      · exact head
      · exact ofn i call
      · exact oa i call

theorem good_beta (h : Good e (inst c a)) (used : 0 < occurrences 0 c) :
    Good (extendTypes bottom e) c ∧ Good e a ∧ (calls 0 c = true → Head e a) := by
  obtain ⟨nf,safe,op⟩ := scan c (s := one a) h
  refine ⟨⟨nf,?_⟩,safe 0 used,op 0⟩
  rintro (_ | i) call
  · rfl
  · exact op (i+1) call

private def Typed (d : List Kind) (g : List Ty) (e : Nat → Ty) (m n w : Term) :=
  ∃ p, F1.HasType d g m p ∧ Fits e n w p

private theorem operator_type (h : Head e w) (r : Result e w p) : p = bottom := by
  cases w with
  | var => exact Eq.trans r h
  | app => exact r
  | lam => contradiction

private theorem app_result (h : Result (extendTypes bottom e) c r) (ha : Result e a bottom) :
    Result e (inst c a) r := by
  cases c with
  | var i =>
    cases i with
    | zero => exact (show r = bottom from h).symm ▸ ha
    | succ i => exact h
  | app => exact h
  | lam => trivial

private theorem poly_result (h : Result (fresh e) c r) (ha : Result e a q) :
    Result e (inst c a) (instantiate r q) := by
  cases c with
  | var i =>
    cases i with
    | zero =>
      rw [show r = .var 0 from h]
      exact ha
    | succ i =>
      rw [show r = Ty.rename Nat.succ (e i) from h]
      change instantiate _ _ = e i
      unfold instantiate
      rw [ConversionCore.tySR]
      exact ConversionCore.tyIdentity _
  | app =>
    rw [show r = bottom from h]
    rfl
  | lam => trivial

private theorem use_scheme (scheme : Scheme e c p) (good : calls 0 c = true → Head e a)
    (fn : F1.HasType d g f p) (arg : F1.HasType d g u q) (res : Result e a q) :
    ∃ r, F1.HasType d g (.app f u) r ∧ Result e (inst c a) r := by
  unfold Scheme at scheme
  split at scheme
  · next hit =>
    obtain ⟨r,rfl,ok⟩ := scheme
    obtain rfl := operator_type (good hit) res
    exact ⟨r,.app fn arg,app_result ok res⟩
  · obtain ⟨r,rfl,ok⟩ := scheme
    exact ⟨_,.app (.inst fn (F1.Boundary.typing_is_proper arg)) arg,poly_result ok res⟩

private theorem finish_app
    (l : ∀ {v}, Develop F v → Good e v → Typed d g e f F v)
    (r : ∀ {v}, Develop U v → Good e v → Typed d g e u U v)
    (dev : Develop (.app F U) w) (ok : Good e w) :
    Typed d g e (.app f u) (.app F U) w := by
  cases dev with
  | app fn arg =>
    obtain ⟨gl,gr,head⟩ := good_app ok
    obtain ⟨p,hf,fit⟩ := l fn gl
    obtain ⟨q,hu,_⟩ := r arg gr
    obtain rfl := operator_type head fit.1
    have kq := F1.Boundary.typing_is_proper hu
    exact ⟨bottom,.app (.inst hf (.arr kq kb)) hu,rfl,by simp⟩
  | @beta b B a A fn arg used =>
    obtain ⟨gb,ga,call⟩ := good_beta ok used
    have gl : Good e (.lam B) := ⟨gb.1,fun i x => gb.2 (i+1) x⟩
    obtain ⟨p,hf,fit⟩ := l (.lam fn) gl
    obtain ⟨q,hu,res⟩ := r arg ga
    obtain ⟨t,app,final⟩ := use_scheme (fit.2 _ _ rfl rfl) call hf hu res.1
    exact ⟨t,app,final,by simp⟩

private def Route (m n : Term) : Prop :=
  ∀ {d g e s w}, Env d g e s m → Develop (subst s n) w →
    Good e w → Typed d g e m (subst s n) w

private def extend (a : Term) (s : Nat → Term) : Nat → Term
  | 0 => a
  | i+1 => s i

private theorem under_substitution (s : Nat → Term) (b u : Term) :
    subst s (inst b u) = subst (extend (subst s u) s) b := by
  simp only [inst, TermCandidates.subst_subst]
  congr 1
  funext i
  cases i <;> rfl

private theorem as_instance (s : Nat → Term) (b u : Term) :
    subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
  simp only [inst, TermCandidates.subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [one,subst,lift,TermCandidates.subst_rename]
    exact ((VariableSpine.subst_vars (s i) id).trans (rename_id _)).symm

private theorem begin_env (m : Term) :
    Env [] (context (freeWidth m)) (fun _ => bottom) Term.var m := by
  intro i use
  have bound : i < freeWidth m := by
    exact Nat.lt_of_not_ge (fun far => (Nat.ne_of_gt use) (OneUnusedSplice.no_far_use m i far))
  exact ⟨bottom,.var i,by simp [context,bound],kb,.var i,rfl,rfl,by simp⟩

/- The four independent scope and support obligations are explicit
parameters until their proofs are integrated. -/
section
variable (under_bottom : ∀ {d g e s b}, Env d g e s (.lam b) →
    Env d (bottom :: g) (extendTypes bottom e) (lift s) b)
  (under_fresh : ∀ {d g e s b}, Env d g e s (.lam b) →
    Env (.star :: d) (.var 0 :: g.map (Ty.rename Nat.succ)) (fresh e) (lift s) b)
  (fresh_good : ∀ {e c}, Good e (.lam c) → calls 0 c = false → Good (fresh e) c)
  (support : ∀ {B U W} (e : Nat → Ty), 0 < occurrences 0 B →
    Develop (inst B U) W → Good e W → ∃ V, Develop U V ∧ Good e V)
include under_bottom under_fresh fresh_good support

private theorem restore (dev : Develop m n) : Route m n := by
  induction dev with
  | var i =>
    intro d g e s w env second ok
    obtain ⟨p,v,look,kp,step,nv,fit⟩ := env i (by simp [occurrences])
    have unique : some v = some w :=
      (NormalHead.normalDevelopment_complete step nv).symm.trans
        (NormalHead.normalDevelopment_complete second ok.1)
    cases Option.some.inj unique
    exact ⟨p,.var look kp,fit⟩
  | @lam b B _ ih =>
    intro d g e s w env second ok
    change Develop (.lam (subst (lift s) B)) w at second
    cases second with
    | @lam _ c inner =>
      cases test : calls 0 c with
      | false =>
        obtain ⟨p,hp,fit⟩ := ih (under_fresh env) inner (fresh_good ok test)
        refine ⟨.all .star (.arr (.var 0) p),.gen (.lam (.var rfl) hp),trivial,?_⟩
        rintro z t _ eq
        cases Term.lam.inj eq
        unfold Scheme
        rw [if_neg (by simp [test])]
        exact ⟨p,rfl,fit.1⟩
      | true =>
        obtain ⟨p,hp,fit⟩ := ih (under_bottom env) inner (good_lam ok)
        refine ⟨.arr bottom p,.lam kb hp,trivial,?_⟩
        rintro z t _ eq
        cases Term.lam.inj eq
        unfold Scheme
        rw [if_pos test]
        exact ⟨p,rfl,fit.1⟩
  | app _ _ l r =>
    intro d g e s w env second ok
    exact finish_app
      (fun h => l (s := s) (fun i use => env i (by simp only [occurrences]; omega)) h)
      (fun h => r (s := s) (fun i use => env i (by simp only [occurrences]; omega)) h)
      second ok
  | @beta b B u U _ _ pos l r =>
    intro d g e s w env second ok
    have used : 0 < occurrences 0 (subst (lift s) B) := by
      rwa [RelevantSupport.occurrences_lift]
    have image := second
    rw [as_instance] at image
    obtain ⟨v,sub,good⟩ := support e used image ok
    obtain ⟨p,hp,fit⟩ := r (s := s)
      (fun i use => env i (by simp only [occurrences]; omega)) sub good
    have kp := F1.Boundary.typing_is_proper hp
    have contextBody : Env d (p :: g) e (extend (subst s U) s) b := by
      rintro (_ | i) use
      · exact ⟨p,v,rfl,kp,sub,good.1,fit⟩
      · exact env i (by simp only [occurrences]; omega)
    rw [under_substitution] at second ⊢
    obtain ⟨q,hq,final⟩ := l contextBody second ok
    exact ⟨q,.app (.lam kp hq) hp,final⟩

/-- Two successive positive developments to full β-normal form suffice
to type the original raw term, including terms with free variables. -/
theorem typable_of_scope_and_support (first : Develop m n) (second : Develop n w) (nf : redexes w = 0) :
    F1.Typable m := by
  have eq : subst Term.var n = n := (VariableSpine.subst_vars n id).trans (rename_id n)
  obtain ⟨q,hq,_⟩ := restore under_bottom under_fresh fresh_good support first (begin_env m) (by rwa [eq]) (w := w) ⟨nf,by simp⟩
  exact ⟨[],_,q,trivial,fun _ h => (List.mem_replicate.mp h).2 ▸ kb,hq⟩

/-- When V can be applied to itself in the last round, its supplier
either takes bottom or has a universally quantified arrow. -/
theorem self_input_of_scope_and_support (first : Develop m V) (last : Develop (.app V V) w)
    (nf : redexes w = 0) (width : freeWidth m ≤ k) :
    F1.HasType [] (context k) m bottom ∨
      ∃ r, F1.HasType [] (context k) m (.all .star (.arr (.var 0) r)) := by
  have ok : Good (fun _ => bottom) w := ⟨nf,by simp⟩
  have eq : subst Term.var V = V := (VariableSpine.subst_vars V id).trans (rename_id V)
  have ih : ∀ {v}, Develop V v → Good (fun _ => bottom) v →
      Typed [] (context (freeWidth m)) (fun _ => bottom) m V v := by
    intro v dev good
    simpa only [eq] using (restore under_bottom under_fresh fresh_good support first (begin_env m)
      (w := v) (by rwa [eq]) good)
  cases last with
  | app l _ =>
    obtain ⟨good,_,head⟩ := good_app ok
    obtain ⟨p,typed,fit⟩ := ih l good
    obtain rfl := operator_type head fit.1
    exact .inl (FreeOperand.grow typed width)
  | @beta b B _ A l a used =>
    obtain ⟨good,_,op⟩ := good_beta ok used
    obtain ⟨p,typed,fit⟩ := ih (.lam l) ⟨good.1,by simp⟩
    have uncalled : calls 0 B ≠ true := by
      intro t
      have head := op t
      cases a
      contradiction
    have type := fit.2 b B rfl rfl
    unfold Scheme at type
    rw [if_neg uncalled] at type
    obtain ⟨r,rfl,_⟩ := type
    exact .inr ⟨r,FreeOperand.grow typed width⟩
end

end FrontierResearch.Lowering.RoundPair
