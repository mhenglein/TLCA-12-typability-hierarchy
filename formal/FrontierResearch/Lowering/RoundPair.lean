import FrontierResearch.Lowering.RoundPairScope
import FrontierResearch.Lowering.RoundPairSupport

/-! Carry a declaration back through the first development. A redex
contracted in the second development can ask only for the first arrow
of a lambda that was already present when that development began. -/
namespace FrontierResearch.Lowering.RoundPair
open RoundPairTyping RoundPairScope RoundPairSupport
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)
open CriticalDemands SubjectPreservation

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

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
theorem typable (first : Develop m n) (second : Develop n w) (nf : redexes w = 0) :
    F1.Typable m := by
  have eq : subst Term.var n = n := (VariableSpine.subst_vars n id).trans (rename_id n)
  obtain ⟨q,hq,_⟩ := restore first (begin_env m) (by rwa [eq]) (w := w) ⟨nf,by simp⟩
  exact ⟨[],_,q,trivial,fun _ h => (List.mem_replicate.mp h).2 ▸ kb,hq⟩

/-- When V can be applied to itself in the last round, its supplier
either takes bottom or has a universally quantified arrow. -/
theorem self_input (first : Develop m V) (last : Develop (.app V V) w)
    (nf : redexes w = 0) (width : freeWidth m ≤ k) :
    F1.HasType [] (context k) m bottom ∨
      ∃ r, F1.HasType [] (context k) m (.all .star (.arr (.var 0) r)) := by
  have ok : Good (fun _ => bottom) w := ⟨nf,by simp⟩
  have eq : subst Term.var V = V := (VariableSpine.subst_vars V id).trans (rename_id V)
  have ih : ∀ {v}, Develop V v → Good (fun _ => bottom) v →
      Typed [] (context (freeWidth m)) (fun _ => bottom) m V v := by
    intro v dev good
    simpa only [eq] using (restore first (begin_env m)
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

/-- Every pair of non-erasing developments from a critical term
leaves a redex. No minimality premise is needed beyond failure. -/
theorem critical (h : CriticalHead.Critical m) (first : Develop m n) (second : Develop n w) :
    0 < redexes w :=
  Nat.pos_of_ne_zero (fun nf => h.fails (typable first second nf))


/-- A positive development to a bare variable preserves every choice
of type for that variable, under the original context. -/
theorem projection (dev : Develop m n) (eq : n = .var i)
    (h : F1.HasType d g (.var i) t) : F1.HasType d g m t := by
  induction dev generalizing i g with
  | var => exact eq.symm ▸ h
  | lam | app => contradiction
  | @beta b B u U db du used l r =>
    cases B with
    | lam | app => contradiction
    | var j =>
      cases j with
      | succ => simp [occurrences] at used
      | zero =>
        have arg := r eq h
        have kt := F1.Boundary.typing_is_proper h
        have prev : F1.HasType d (t :: g) (.var 0) t := .var rfl kt
        exact .app (.lam kt (l rfl prev)) arg

private abbrev ident := Ty.all .star (.arr (.var 0) (.var 0))

theorem as_argument (h : F1.HasType [.star] g m p)
    (ok : Result (fresh (fun _ => bottom)) c p) (neutral : ∀ b, c ≠ .lam b) :
    F1.HasType [.star] g m (.var 0) := by
  have alt : p = .var 0 ∨ p = bottom := by
    cases c with
    | var i =>
      cases i with
      | zero => exact .inl ok
      | succ => exact .inr ok
    | app => exact .inr ok
    | lam b => exact (neutral b rfl).elim
  rcases alt with rfl | rfl
  · exact h
  · exact .inst h (.var rfl)

/-- The first endpoint is a literal lambda *before* substituting s.
This excludes a mere variable whose declaration might force its result.
A beta step yielding such a lambda can also project its operand directly. -/
private theorem at_visible (p : Ty)
    (make : ∀ {g t z}, F1.HasType [.star] (.var 0 :: g.map (Ty.rename Nat.succ)) z t →
      Result (fresh (fun _ => bottom)) c t → F1.HasType [] g (.lam z) p)
    (dev : Develop m n) (visible : ∃ b, n = .lam b)
    (env : Env [] g (fun _ => bottom) s m)
    (last : Develop (subst s n) (.lam c)) (nf : redexes c = 0)
    (passive : calls 0 c = false) :
    F1.HasType [] g m p := by
  have ok : Good (fun _ => bottom) (.lam c) := ⟨nf,by simp⟩
  induction dev generalizing s g with
  | var | app => obtain ⟨_,eq⟩ := visible; contradiction
  | @lam b B body _ =>
    change Develop (.lam (subst (lift s) B)) (.lam c) at last
    cases last with
    | lam second =>
      obtain ⟨p,typed,fit⟩ := restore body (under_fresh env) second (fresh_good ok passive)
      exact make typed fit.1
  | @beta b B u U db du used l r =>
    have argEnv : Env [] g (fun _ => bottom) s u :=
      fun i use => env i (by simp only [occurrences]; omega)
    cases B with
    | app => obtain ⟨_,eq⟩ := visible; contradiction
    | var j =>
      cases j with
      | succ => simp [occurrences] at used
      | zero =>
        have arg := r visible argEnv last
        have k := F1.Boundary.typing_is_proper arg
        have prev : F1.HasType [] (p :: g) (.var 0) p := .var rfl k
        exact .app (.lam k (projection db rfl prev)) arg
    | lam B =>
      have pos : 0 < occurrences 0 (subst (lift s) (.lam B)) := by
        rwa [RelevantSupport.occurrences_lift]
      have image := last
      rw [as_instance] at image
      obtain ⟨v,sub,good⟩ := support _ pos image ok
      obtain ⟨p,hp,fit⟩ := restore du argEnv sub good
      have kp := F1.Boundary.typing_is_proper hp
      have inner : Env [] (p :: g) (fun _ => bottom) (extend (subst s U) s) b := by
        rintro (_ | i) use
        · exact ⟨p,v,rfl,kp,sub,good.1,fit⟩
        · exact env i (by simp only [occurrences]; omega)
      rw [under_substitution] at last
      exact .app (.lam kp (l ⟨_,rfl⟩ inner last)) hp

/-- The supplier itself can be a redex. Reaching a lambda in the first
round and a neutral body that never calls its parameter in the second
round suffices for the polymorphic identity type on the original term. -/
theorem identity_input (first : Develop m (.lam b)) (last : Develop b c)
    (nf : redexes c = 0) (passive : calls 0 c = false) (neutral : ∀ a, c ≠ .lam a)
    (width : freeWidth m ≤ k) :
    F1.HasType [] (context k) m (.all .star (.arr (.var 0) (.var 0))) := by
  have same : subst Term.var (.lam b) = .lam b :=
    (VariableSpine.subst_vars _ id).trans (rename_id _)
  have step : Develop (subst Term.var (.lam b)) (.lam c) := by rw [same]; exact .lam last
  exact FreeOperand.grow
    (at_visible ident (fun h ok => .gen (.lam (.var rfl) (as_argument h ok neutral)))
      first ⟨_,rfl⟩ (begin_env m) step nf passive) width

/-- For an image other than I, a passive, neutral body can be typed
at bottom before abstracting. Choose an independent result type there,
while the arrow is still being built. -/
theorem independent_input (first : Develop m (.lam b)) (last : Develop b c)
    (nf : redexes c = 0) (passive : calls 0 c = false) (neutral : ∀ a, c ≠ .lam a)
    (other : c ≠ .var 0) (width : freeWidth m ≤ k) :
    F1.HasType [] (context k) m (.all .star (.all .star (.arr (.var 1) (.var 0)))) := by
  have same : subst Term.var (.lam b) = .lam b :=
    (VariableSpine.subst_vars _ id).trans (rename_id _)
  have step : Develop (subst Term.var (.lam b)) (.lam c) := by rw [same]; exact .lam last
  apply FreeOperand.grow _ width
  refine at_visible _ ?_ first ⟨_,rfl⟩ (begin_env m) step nf passive
  intro g t z h ok
  have eq : t = bottom := by
    cases c with
    | app => exact ok
    | lam => exact (neutral _ rfl).elim
    | var i => cases i with
      | zero => exact (other rfl).elim
      | succ => exact ok
  subst t
  have up := F1Abstraction.type_subst (e := [.star,.star])
    (s := fun i => .var (Nat.succ i)) h (by
      intro i k look _
      exact .var look)
  have shift : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun a => ConversionNormal.substVarRename a Nat.succ
  rw [shift] at up
  exact .gen (.gen (.lam (.var rfl) (.inst up (.var rfl))))

/-- Read both result and lambda information from the two-round proof
in the uniform bottom context. -/
theorem at_input (first : Develop m V) (last : Develop V W)
    (nf : redexes W = 0) (width : freeWidth m ≤ k) :
    ∃ p, F1.HasType [] (context k) m p ∧ Fits (fun _ => bottom) V W p := by
  have eq : subst Term.var V = V := (VariableSpine.subst_vars V id).trans (rename_id _)
  have ok : Good (fun _ => bottom) W := ⟨nf,by simp⟩
  obtain ⟨p,typed,fit⟩ := restore first (begin_env m) (w := W) (by rwa [eq]) ok
  rw [eq] at fit
  exact ⟨p,FreeOperand.grow typed width,fit⟩

/-- Reconstruct a term under an assignment of normal images to its free
variables, keeping the outer shape of the result. -/
theorem replay (env : Env d g e s b) (step : Develop (subst s b) w)
    (ok : Good e w) : ∃ p, F1.HasType d g b p ∧ Fits e (subst s b) w p :=
  restore (.refl b) env step ok

end FrontierResearch.Lowering.RoundPair
