import FrontierResearch.Lowering.CriticalSpine
import FrontierResearch.Lowering.ProbeSingleStep
import FrontierResearch.Lowering.NormalHead

/-! Choose one declaration before inspecting any call. It can serve
a whole parallel round of applications created by a substitution,
including nested calls and copies inside the actual arguments. -/
namespace FrontierResearch.Lowering.CriticalPositiveCall

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands
open FreeHeadLowering (bottom)
open ProbeSingleStep SingleRedex FixedOperator PolymorphicExpansion

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private def Neutral (r : Term) := ∀ c, r ≠ .lam c

/-- A neutral image must allow any use. For a lambda image, one type suffices. -/
private def Ready (d : List Kind) (g : List Ty) (m r : Term) : Prop :=
  ∃ p, F1.HasType d g m p ∧ (Neutral r → p = bottom)

private def Env (d : List Kind) (g : List Ty) (s : Nat → Term) (m : Term) : Prop :=
  ∀ i, i < freeWidth m → Ready d g (.var i) (s i)

private theorem parts (h : redexes (.app f a) = 0) :
    redexes f = 0 ∧ redexes a = 0 ∧ Neutral f := by
  unfold redexes at h
  refine ⟨by omega,by omega,?_⟩
  rintro c rfl
  change 1 + redexes (.lam c) + redexes a = 0 at h
  omega

private theorem combine (l : Ready d g f F) (r : Ready d g a A) (ne : Neutral F) :
    Ready d g (.app f a) (.app F A) := by
  obtain ⟨t,fn,use⟩ := l
  obtain ⟨p,arg,_⟩ := r
  have atBot : F1.HasType d g f bottom := use ne ▸ fn
  exact ⟨bottom,.app (.inst atBot (.arr (F1.Boundary.typing_is_proper arg) kb)) arg,
    fun _ => rfl⟩

private theorem older (h : Ready d g (.var i) v) :
    Ready d (bottom :: g) (.var (i+1)) (rename Nat.succ v) := by
  obtain ⟨p,typed,ok⟩ := h
  refine ⟨p,typing_weaken_head typed bottom,fun ne => ok ?_⟩
  rintro c rfl
  exact ne _ rfl

private theorem normal (m : Term) (e : Env d g s m)
    (nf : redexes (subst s m) = 0) : Ready d g m (subst s m) := by
  induction m generalizing s g with
  | var i => exact e i (Nat.lt_succ_self i)
  | lam b ih =>
    have inside : Env d (bottom :: g) (lift s) b := by
      intro i lt
      cases i with
      | zero => exact ⟨_,.var rfl kb,fun _ => rfl⟩
      | succ i => exact older (e i (by simp only [freeWidth]; omega))
    obtain ⟨_,body,_⟩ := ih inside nf
    exact ⟨_,.lam kb body,fun ne => (ne _ rfl).elim⟩
  | app f a l r =>
    obtain ⟨lf,ra,ne⟩ := parts (f := subst s f) (a := subst s a) nf
    exact combine (l (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))) lf)
      (r (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))) ra) ne

private theorem parameter (c a : Term) (kp : F1.HasKind d p .star)
    (ok : Neutral a → p = bottom) (nf : redexes (inst c a) = 0) :
    Ready d (p :: context (freeWidth c)) c (inst c a) := by
  apply normal c _ nf (s := one a)
  intro i lt
  cases i with
  | zero => exact ⟨_,.var rfl kp,ok⟩
  | succ i =>
    have pos : i < freeWidth c := by omega
    exact ⟨bottom,.var (by simp [context,pos]) kb,fun _ => rfl⟩

private def Accepts (p : Ty) (c a : Term) :=
  ∀ {g i v}, F1.HasType [] g (.var i) p → Ready [] g v a →
    Ready [] g (.app (.var i) v) (inst c a)

/-- One p works at every call of this image that can finish immediately. -/
private def Uniform (u : Term) (p : Ty) :=
  (Neutral u → p = bottom) ∧
  ∀ {c a}, u = .lam c → redexes (inst c a) = 0 → Accepts p c a

private theorem neutral_rename (v : Term) (r : Nat → Nat) :
    Neutral (rename r v) ↔ Neutral v := by
  cases v <;> simp [Neutral,rename]

private theorem renamed (r : Nat → Nat) (h : Ready d g m v) :
    Ready d g m (rename r v) := by
  obtain ⟨p,ht,ok⟩ := h
  exact ⟨p,ht,fun ne => ok ((neutral_rename _ _).mp ne)⟩

private theorem remove_rename (h : Ready d g m (rename r v)) :
    Ready d g m v := by
  obtain ⟨p,ht,ok⟩ := h
  exact ⟨p,ht,fun ne => ok ((neutral_rename _ _).mpr ne)⟩

private theorem shifted (h : Uniform u p) : Uniform (rename Nat.succ u) p := by
  refine ⟨fun ne => h.1 ((neutral_rename _ _).mp ne),?_⟩
  intro c a eq nf
  cases u with
  | var | app => contradiction
  | lam b =>
    obtain rfl := Term.lam.inj eq
    have cancel : rename Nat.pred (inst (rename (upRen Nat.succ) b) a) =
        inst b (rename Nat.pred a) := by
      simp only [inst,TermCandidates.rename_subst,TermCandidates.subst_rename]
      congr 1
      funext i
      cases i <;> rfl
    have good : redexes (inst b (rename Nat.pred a)) = 0 := by
      rw [← cancel,VariableSpine.redexes_rename]
      exact nf
    intro g i v fn arg
    have ready := h.2 rfl good fn (renamed Nat.pred arg)
    rw [← cancel] at ready
    exact remove_rename ready

/-- If a lambda can be the argument, use a fresh X for the parameter.
The type of the body can then be specialized at the actual argument.
A bare parameter as result is the identity case. -/
private theorem generic (nf : redexes (inst c (.lam b)) = 0) :
    ∃ p, F1.HasType [] (context (freeWidth c)) (.lam c) p ∧ Uniform (.lam c) p := by
  by_cases ident : c = .var 0
  · subst c
    have op : F1.HasType [] (context (freeWidth (.var 0))) Term.identity Rigid.unitTy :=
      .gen (.lam (.var rfl) (.var rfl (.var rfl)))
    refine ⟨_,op,fun ne => (ne _ rfl).elim,?_⟩
    intro z a eq
    cases eq
    rintro _ g i v fn ⟨q,h,ok⟩
    exact ⟨q,.app (.inst fn (F1.Boundary.typing_is_proper h)) h,ok⟩
  have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
  obtain ⟨t,body,ok⟩ := parameter c (.lam b) kx (fun ne => (ne _ rfl).elim) nf
  have op : F1.HasType [] (context (freeWidth c)) (.lam c) (.all .star (.arr (.var 0) t)) := by
    apply F1.HasType.gen
    simpa [context,bottom] using F1.HasType.lam kx body
  refine ⟨_,op,fun ne => (ne _ rfl).elim,?_⟩
  intro z a eq
  cases eq
  rintro _ g i v fn ⟨q,h,_⟩
  refine ⟨instantiate t q,.app (.inst fn (F1.Boundary.typing_is_proper h)) h,?_⟩
  intro result
  have ne : Neutral (inst c (.lam b)) := by
    cases c with
    | var i =>
      cases i with
      | zero => exact (ident rfl).elim
      | succ => exact fun _ eq => by cases eq
    | lam => exact (result _ rfl).elim
    | app => exact fun _ eq => by cases eq
  rw [ok ne]
  rfl

/-- Otherwise, only neutral arguments can give a normal result.
They all supply the same type ∀Z.Z. -/
private theorem specific (old : redexes c = 0)
    (no : ¬ ∃ b, redexes (inst c (.lam b)) = 0) :
    ∃ p, F1.HasType [] (context (freeWidth c)) (.lam c) p ∧ Uniform (.lam c) p := by
  have forget : inst c (.var 0) = rename Nat.pred c := by
    rw [inst,← VariableSpine.subst_vars]
    congr 1
    funext i
    cases i <;> rfl
  have nf : redexes (inst c (.var 0)) = 0 := by
    rw [forget,VariableSpine.redexes_rename,old]
  obtain ⟨t,body,ok⟩ := parameter c (.var 0) (d := []) kb (fun _ => rfl) nf
  refine ⟨_,.lam kb body,fun ne => (ne _ rfl).elim,?_⟩
  intro z a eq
  cases eq
  rintro norm g i v fn ⟨q,h,force⟩
  have ne : Neutral a := by
    rintro b rfl
    exact no ⟨b,norm⟩
  refine ⟨t,.app fn (show F1.HasType [] g v bottom from force ne ▸ h),?_⟩
  intro result
  apply ok
  rw [forget,neutral_rename]
  rintro d rfl
  exact result _ rfl

private theorem unshift (h : F1.HasType [] (context j) (rename r v) p)
    (le : freeWidth v ≤ n) : F1.HasType [] (context n) v p := by
  apply unrename h v r _ rfl
  intro i use a look
  have lt : i < n := by
    by_cases hit : freeWidth v ≤ i
    · exact (Nat.ne_of_gt use (OneUnusedSplice.no_far_use v i hit)).elim
    · omega
  have eq := (List.mem_replicate.mp (List.mem_of_getElem? look)).2
  subst a
  simp [context,lt]

private def Slot (g : List Ty) (i : Nat) (v : Term) : Prop :=
  redexes v = 0 ∧ ∃ p, F1.HasType [] g (.var i) p ∧ Uniform v p

private def Slots (g : List Ty) (s : Nat → Term) (m : Term) : Prop :=
  ∀ i, i < freeWidth m → Slot g i (s i)

private theorem variableSlot (look : g[i]? = some bottom) : Slot g i (.var j) :=
  ⟨rfl,bottom,.var look kb,(fun _ => rfl),by intro c _ eq; cases eq⟩

private theorem under (e : Slots g s (.lam b)) :
    Slots (bottom :: g) (lift s) b := by
  intro i lt
  cases i with
  | zero => exact variableSlot rfl
  | succ i =>
    obtain ⟨nf,p,h,ok⟩ := e i (by simp only [freeWidth]; omega)
    exact ⟨by simp [lift,VariableSpine.redexes_rename,nf],p,typing_weaken_head h bottom,
      shifted ok⟩

private theorem defaultType (nf : redexes u = 0) (su : freeWidth u ≤ n)
    (ne : Neutral u) : F1.HasType [] (context n) u bottom := by
  have same : subst Term.var u = u := (VariableSpine.subst_vars u id).trans (rename_id u)
  have e : Env [] (context n) Term.var u := by
    intro i lt
    have pos := Nat.lt_of_lt_of_le lt su
    exact ⟨_,.var (by simp [context,pos]) kb,fun _ => rfl⟩
  obtain ⟨p,h,ok⟩ := normal u e (by rw [same,nf])
  rw [same] at ok
  exact ok ne ▸ h

private theorem choose (nf : redexes u = 0) (su : freeWidth u ≤ n) :
    ∃ p, F1.HasType [] (context n) u p ∧ Uniform u p := by
  by_cases ne : Neutral u
  · exact ⟨_,defaultType nf su ne,fun _ => rfl,by intro c _ hit; exact (ne c hit).elim⟩
  obtain ⟨c,rfl⟩ := Classical.not_forall.mp (show ¬ ∀ c, u ≠ .lam c from ne) |>.imp
    (fun _ h => Classical.byContradiction h)
  have canon : ∃ p, F1.HasType [] (context (freeWidth c)) (.lam c) p ∧ Uniform (.lam c) p := by
    by_cases existsLam : ∃ b, redexes (inst c (.lam b)) = 0
    · obtain ⟨_,h⟩ := existsLam
      exact generic h
    · exact specific nf existsLam
  obtain ⟨p,typed,ok⟩ := canon
  have lifted : F1.HasType [] (context (freeWidth c)) (rename id (.lam c)) p := by
    rw [rename_id]; exact typed
  exact ⟨p,unshift lifted su,ok⟩

private theorem start (nf : redexes u = 0) (su : freeWidth u ≤ n)
    (sb : freeWidth b ≤ n+1) :
    ∃ p, F1.HasType [] (context n) u p ∧ Slots (p :: context n) (one u) b := by
  obtain ⟨p,hu,ok⟩ := choose nf su
  refine ⟨p,hu,?_⟩
  intro i lt
  cases i with
  | zero => exact ⟨nf,p,.var rfl (F1.Boundary.typing_is_proper hu),ok⟩
  | succ i =>
    have pos : i < n := by omega
    exact variableSlot (by simp [context,pos])

/-- A parallel round may erase a developed argument if that argument
is already normal. At a used binder there is no extra restriction. -/
inductive Round : Term → Term → Prop where
  | var (i : Nat) : Round (.var i) (.var i)
  | lam : Round b B → Round (.lam b) (.lam B)
  | app : Round f F → Round v V → Round (.app f v) (.app F V)
  | beta : Round b B → Round v V → (0 < occurrences 0 B ∨ redexes V = 0) →
      Round (.app (.lam b) v) (inst B V)

theorem Round.refl (m : Term) : Round m m := by
  induction m with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

theorem of_develop (d : NormalHead.Develop m w) : Round m w := by
  induction d with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | beta _ _ pos l r => exact .beta l r (.inl pos)

private theorem fixed (r : Round m w) (nf : redexes m = 0) : m = w := by
  induction r with
  | var => rfl
  | lam _ ih => rw [ih nf]
  | app _ _ l r =>
    obtain ⟨f,a,_⟩ := parts nf
    rw [l f,r a]
  | beta => exact ((parts nf).2.2 _ rfl).elim

private theorem survives (m : Term) (nf : redexes (subst s m) = 0)
    (use : 0 < occurrences i m) : redexes (s i) = 0 := by
  induction m generalizing i s with
  | var j =>
    by_cases same : i = j
    · subst j; exact nf
    simp [occurrences,same] at use
  | lam b ih =>
    have below := ih (s := lift s) (i := i+1) nf use
    simpa [lift, VariableSpine.redexes_rename] using below
  | app f v l r =>
    obtain ⟨a,b,_⟩ := parts nf
    change 0 < occurrences i f + occurrences i v at use
    by_cases left : 0 < occurrences i f
    · exact l a left
    exact r b (by omega)

/-- Every actual call uses the declaration chosen at the start.
The recursive argument may contain further calls to the same function. -/
private theorem replay (b : Term) (e : Slots g s b) (old : redexes b = 0)
    (rnd : Round (subst s b) w) (nf : redexes w = 0) : Ready [] g b w := by
  induction b generalizing s g w with
  | var i =>
    obtain ⟨normal,_,h,ok⟩ := e i (Nat.lt_succ_self i)
    rw [← fixed rnd normal]
    exact ⟨_,h,ok.1⟩
  | lam b ih =>
    change Round (.lam (subst (lift s) b)) w at rnd
    cases rnd with
    | lam t =>
      obtain ⟨_,typed,_⟩ := ih (under e) old t nf
      exact ⟨_,.lam kb typed,fun ne => (ne _ rfl).elim⟩
  | app f v l r =>
    obtain ⟨ofn,oarg,notLam⟩ := parts old
    have left : Slots g s f := fun i lt => e i (Nat.lt_of_lt_of_le lt (Nat.le_max_left ..))
    have right : Slots g s v := fun i lt => e i (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))
    change Round (.app (subst s f) (subst s v)) w at rnd
    generalize lf : subst s f = F at rnd
    cases rnd with
    | app t z =>
      subst F
      obtain ⟨nw,nv,ne⟩ := parts nf
      exact combine (l left ofn t nw) (r right oarg z nv) ne
    | @beta c C _ A t z ok =>
      have na : redexes A = 0 := ok.elim
        (fun pos => survives C (s := one A) (i := 0) nf pos) id
      have arg := r right oarg z na
      cases f with
      | app => contradiction
      | lam d => exact (notLam d rfl).elim
      | var i =>
        obtain ⟨nc,p,typed,can⟩ := left i (Nat.lt_succ_self i)
        have eq : s i = .lam c := lf
        rw [eq] at nc
        have same := fixed t nc
        subst C
        exact can.2 eq nf typed arg

/-- One declaration simultaneously serves all such rounds and
normal endpoints. The uncontracted term keeps its original syntax. -/
theorem uniform (body : redexes b = 0) (arg : redexes u = 0)
    (su : freeWidth u ≤ n) (sb : freeWidth b ≤ n+1) :
    ∃ p, F1.HasType [] (context n) u p ∧
      ∀ w, Round (inst b u) w → redexes w = 0 →
        ∃ t, F1.HasType [] (p :: context n) b t ∧
          ((∀ c, w ≠ .lam c) → t = bottom) := by
  obtain ⟨p,hu,e⟩ := start arg su sb
  exact ⟨p,hu,fun _ rnd nf => replay b e body rnd nf⟩

theorem round (body : redexes b = 0) (arg : redexes u = 0)
    (rnd : Round (inst b u) w) (nf : redexes w = 0) :
    F1.Typable (.app (.lam b) u) := by
  let n := max (freeWidth u) (freeWidth b)
  obtain ⟨p,hu,applyAt⟩ := uniform (n := n) body arg (Nat.le_max_left ..)
    (Nat.le_succ_of_le (Nat.le_max_right ..))
  obtain ⟨t,hb,_⟩ := applyAt _ rnd nf
  have wf : WellFormed [] (context n) := fun _ h => (List.mem_replicate.mp h).2 ▸ kb
  exact ⟨[],context n,t,trivial,wf,.app (.lam (F1.Boundary.typing_is_proper hu) hb) hu⟩

/-- Q180. One positive parallel development after the outer
substitution can include any number of nested or separate calls. -/
theorem parallel (body : redexes b = 0) (arg : redexes u = 0)
    (dev : NormalHead.Develop (inst b u) w) (nf : redexes w = 0) :
    F1.Typable (.app (.lam b) u) :=
  round body arg (of_develop dev) nf

private theorem oneStep (step : Hit c a m w) (only : redexes m ≤ 1) : Round m w := by
  induction step with
  | beta =>
    change 1 + redexes (.lam c) + redexes a ≤ 1 at only
    exact .beta (.refl _) (.refl _) (.inr (by omega))
  | lam _ ih => exact .lam (ih only)
  | left _ ih =>
    unfold redexes at only
    exact .app (ih (by omega)) (.refl _)
  | right _ ih =>
    unfold redexes at only
    exact .app (.refl _) (ih (by omega))

/-- Q179 when the second call was created by the head contraction.
Even erasure is allowed when there is only one redex left. -/
theorem created (body : redexes b = 0) (arg : redexes u = 0)
    (oneRedex : redexes (inst b u) = 1) (step : Hit c a (inst b u) w)
    (nf : redexes w = 0) : F1.Typable (.app (.lam b) u) :=
  round body arg (oneStep step (Nat.le_of_eq oneRedex)) nf

end FrontierResearch.Lowering.CriticalPositiveCall
