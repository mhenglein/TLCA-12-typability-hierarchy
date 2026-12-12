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

/-- Read leading lambda binders, giving each a bottom domain.
A returned variable retains its declaration. Applications return bottom. -/
def output (e : Nat → Ty) : Term → Ty
  | .var i => e i
  | .lam c => .arr bottom (output (fun | 0 => bottom | i+1 => e i) c)
  | .app _ _ => bottom

/-- The outer parameter has type p. Free variables have type bottom. -/
def result (p : Ty) (c : Term) : Ty :=
  output (fun | 0 => p | _+1 => bottom) c

/-- Inspect the operand alone. Test a lambda body by substituting I once.
If this creates a redex, a neutral argument is required for a normal result. -/
def declaration : Term → Ty
  | .lam c =>
    if redexes (inst c Term.identity) = 0 then
      .all .star (.arr (.var 0) (result (.var 0) c))
    else .arr bottom (result bottom c)
  | _ => bottom

private def Env (d : List Kind) (g : List Ty) (types : Nat → Ty)
    (s : Nat → Term) (m : Term) : Prop :=
  ∀ i, i < freeWidth m → F1.HasType d g (.var i) (types i) ∧ (Neutral (s i) → types i = bottom)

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

private theorem normal (m : Term) (e : Env d g types s m)
    (nf : redexes (subst s m) = 0) :
    F1.HasType d g m (output types m) ∧ (Neutral (subst s m) → output types m = bottom) := by
  induction m generalizing s g types with
  | var i => exact e i (Nat.lt_succ_self i)
  | lam b ih =>
    have inside : Env d (bottom :: g) (fun | 0 => bottom | i+1 => types i) (lift s) b := by
      intro i lt
      cases i with
      | zero => exact ⟨.var rfl kb,fun _ => rfl⟩
      | succ i =>
        obtain ⟨h,ok⟩ := e i (by simp only [freeWidth]; omega)
        refine ⟨typing_weaken_head h bottom,fun ne => ok ?_⟩
        intro c eq
        exact ne (rename (upRen Nat.succ) c) (by simp [lift,eq,rename])
    exact ⟨.lam kb (ih inside nf).1,fun ne => (ne _ rfl).elim⟩
  | app f a l r =>
    obtain ⟨lf,ra,ne⟩ := parts (f := subst s f) (a := subst s a) nf
    obtain ⟨fn,ok⟩ := l (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))) lf
    have arg := (r (fun i h => e i (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))) ra).1
    rw [ok ne] at fn
    exact ⟨.app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg,fun _ => rfl⟩

private theorem parameter (c a : Term) (kp : F1.HasKind d p .star)
    (ok : Neutral a → p = bottom) (nf : redexes (inst c a) = 0) :
    F1.HasType d (p :: context (freeWidth c)) c (result p c) ∧
      (Neutral (inst c a) → result p c = bottom) := by
  apply normal c _ nf (s := one a) (types := fun | 0 => p | _+1 => bottom)
  intro i lt
  cases i with
  | zero => exact ⟨.var rfl kp,ok⟩
  | succ i =>
    have pos : i < freeWidth c := by omega
    exact ⟨.var (by simp [context,pos]) kb,fun _ => rfl⟩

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

private theorem normalImage (c : Term)
    (map : ∀ i, redexes (s i) = 0 → redexes (t i) = 0 ∧ (Neutral (s i) → Neutral (t i)))
    (nf : redexes (subst s c) = 0) :
    redexes (subst t c) = 0 ∧ (Neutral (subst s c) → Neutral (subst t c)) := by
  induction c generalizing s t with
  | var i => exact map i nf
  | lam c ih =>
    refine ⟨?_,fun ne => (ne _ rfl).elim⟩
    apply (ih (s := lift s) (t := lift t) _ nf).1
    intro i h
    cases i with
    | zero => exact ⟨rfl,id⟩
    | succ i =>
      simp only [lift,VariableSpine.redexes_rename,neutral_rename] at h ⊢
      exact map i h
  | app f v l r =>
    obtain ⟨op,arg,ne⟩ := parts nf
    obtain ⟨fn,ok⟩ := l map op
    have a := (r map arg).1
    have noLam := ok ne
    refine ⟨?_,fun _ _ eq => by cases eq⟩
    change redexes (.app (subst t f) (subst t v)) = 0
    generalize eq : subst t f = F at noLam fn ⊢
    cases F with
    | lam => exact (noLam _ rfl).elim
    | var | app => change 0 + redexes _ + redexes _ = 0; rw [fn,a]

private theorem test_passes (h : redexes (inst c (.lam b)) = 0) :
    redexes (inst c Term.identity) = 0 := by
  apply (normalImage c (s := one (.lam b)) (t := one Term.identity) _ h).1
  intro i _
  cases i with
  | zero => exact ⟨rfl,fun ne => (ne _ rfl).elim⟩
  | succ => exact ⟨rfl,id⟩

/-- Testing I is complete for normal lambda arguments. -/
theorem identity_test (c b : Term) (normalArg : redexes b = 0) :
    redexes (inst c (.lam b)) = 0 ↔ redexes (inst c Term.identity) = 0 := by
  constructor
  · exact test_passes
  · intro h
    apply (normalImage c (s := one Term.identity) (t := one (.lam b)) _ h).1
    intro i _
    cases i with
    | zero => exact ⟨normalArg,fun ne => (ne _ rfl).elim⟩
    | succ => exact ⟨rfl,id⟩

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
  have e : Env [] (context n) (fun _ => bottom) Term.var u := by
    intro i lt
    have pos := Nat.lt_of_lt_of_le lt su
    exact ⟨.var (by simp [context,pos]) kb,fun _ => rfl⟩
  obtain ⟨h,ok⟩ := normal u e (by rw [same,nf])
  rw [same] at ok
  exact ok ne ▸ h

private theorem lambda (nf : redexes c = 0) :
    F1.HasType [] (context (freeWidth c)) (.lam c) (declaration (.lam c)) ∧
      Uniform (.lam c) (declaration (.lam c)) := by
  rw [declaration]
  split
  · next yes =>
    have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
    obtain ⟨body,ok⟩ := parameter c Term.identity kx (fun ne => (ne _ rfl).elim) yes
    refine ⟨.gen ?_,fun ne => (ne _ rfl).elim,?_⟩
    · simpa [context,bottom] using F1.HasType.lam kx body
    intro z a eq _
    cases eq
    rintro g i v fn ⟨q,h,force⟩
    refine ⟨instantiate (result (.var 0) c) q,
      .app (.inst fn (F1.Boundary.typing_is_proper h)) h,?_⟩
    intro ne
    by_cases ident : c = .var 0
    · subst c; exact force ne
    have keep : Neutral (inst c Term.identity) := by
      cases c with
      | var i =>
        cases i with
        | zero => exact (ident rfl).elim
        | succ => exact fun _ eq => by cases eq
      | lam => exact (ne _ rfl).elim
      | app => exact fun _ eq => by cases eq
    rw [ok keep]
    rfl
  · next no =>
    have forget : inst c (.var 0) = rename Nat.pred c := by
      rw [inst,← VariableSpine.subst_vars]
      congr 1
      funext i
      cases i <;> rfl
    have norm : redexes (inst c (.var 0)) = 0 := by
      rw [forget,VariableSpine.redexes_rename,nf]
    obtain ⟨body,ok⟩ := parameter c (.var 0) (d := []) kb (fun _ => rfl) norm
    refine ⟨.lam kb body,fun ne => (ne _ rfl).elim,?_⟩
    intro z a eq good
    cases eq
    rintro g i v fn ⟨q,h,force⟩
    have neutral : Neutral a := by
      rintro b rfl
      exact no (test_passes good)
    refine ⟨_,.app fn (show F1.HasType [] g v bottom from force neutral ▸ h),?_⟩
    intro ne
    apply ok
    rw [forget,neutral_rename]
    rintro d rfl
    exact ne _ rfl

private theorem choose (nf : redexes u = 0) (su : freeWidth u ≤ n) :
    F1.HasType [] (context n) u (declaration u) ∧ Uniform u (declaration u) := by
  cases u with
  | var | app =>
    exact ⟨defaultType nf su (fun _ eq => by cases eq),fun _ => rfl,by intro c _ hit; cases hit⟩
  | lam c =>
    obtain ⟨typed,ok⟩ := lambda (c := c) nf
    have lifted : F1.HasType [] (context (freeWidth c)) (rename id (.lam c)) (declaration (.lam c)) := by
      rw [rename_id]; exact typed
    exact ⟨unshift lifted su,ok⟩

/-- The declaration computed on the raw operand is a type of it. -/
theorem declaration_type (nf : redexes u = 0) (su : freeWidth u ≤ n) :
    F1.HasType [] (context n) u (declaration u) := (choose nf su).1

private theorem start (nf : redexes u = 0) (su : freeWidth u ≤ n)
    (sb : freeWidth b ≤ n+1) :
    Slots (declaration u :: context n) (one u) b := by
  obtain ⟨hu,ok⟩ := choose nf su
  intro i lt
  cases i with
  | zero => exact ⟨nf,_,.var rfl (F1.Boundary.typing_is_proper hu),ok⟩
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
    F1.HasType [] (context n) u (declaration u) ∧
      ∀ w, Round (inst b u) w → redexes w = 0 →
        ∃ t, F1.HasType [] (declaration u :: context n) b t ∧
          ((∀ c, w ≠ .lam c) → t = bottom) := by
  exact ⟨declaration_type arg su,fun _ rnd nf => replay b (start arg su sb) body rnd nf⟩

theorem round (body : redexes b = 0) (arg : redexes u = 0)
    (rnd : Round (inst b u) w) (nf : redexes w = 0) :
    F1.Typable (.app (.lam b) u) := by
  let n := max (freeWidth u) (freeWidth b)
  obtain ⟨hu,applyAt⟩ := uniform (n := n) body arg (Nat.le_max_left ..)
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
