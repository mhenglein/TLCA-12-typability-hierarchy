import FrontierResearch.Lowering.RoundPairTyping

/-! Carry a declaration back through the first development. A redex
contracted in the second development can ask only for the first arrow
of a lambda that was already present when that development began. -/
namespace FrontierResearch.Lowering.RoundPair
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

private theorem unshift_good (h : Good (bind bottom e) (rename Nat.succ m)) : Good e m := by
  exact ⟨by simpa [VariableSpine.redexes_rename] using h.1,
    fun i used => h.2 (i+1) (call_map _ _ used)⟩

private theorem unshift_head (h : Head (bind bottom e) (rename Nat.succ m)) :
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
    Good (bind bottom e) c ∧ Good e a ∧ (calls 0 c = true → Head e a) := by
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

private theorem app_result (h : Result (bind bottom e) c r) (ha : Result e a bottom) :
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

end FrontierResearch.Lowering.RoundPair
