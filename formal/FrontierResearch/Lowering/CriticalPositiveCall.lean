import FrontierResearch.Lowering.CriticalSpine
import FrontierResearch.Lowering.ProbeSingleStep

/-! A call created by substituting a normal operand into a normal
body. The call site selects a declaration. All other copies can use
that very declaration, including copies inside the actual argument. -/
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

/-- Select the declaration before typing the actual argument. When a
lambda is supplied, type c at a fresh proper variable X. Its type can
then be instantiated even at a type containing the declaration itself. -/
private theorem choose (c a : Term) (nf : redexes (inst c a) = 0) :
    ∃ p, F1.HasType [] (context (freeWidth c)) (.lam c) p ∧ Accepts p c a := by
  by_cases ne : Neutral a
  · obtain ⟨t,body,ok⟩ := parameter c a (d := []) kb (fun _ => rfl) nf
    refine ⟨_,.lam kb body,?_⟩
    intro g i v fn arg
    obtain ⟨q,h,force⟩ := arg
    exact ⟨_,.app fn (show F1.HasType [] g v bottom from force ne ▸ h),ok⟩
  · have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
    obtain ⟨t,body,ok⟩ := parameter c a kx (fun h => (ne h).elim) nf
    have op : F1.HasType [] (context (freeWidth c)) (.lam c) (.all .star (.arr (.var 0) t)) := by
      apply F1.HasType.gen
      simpa [context,bottom] using F1.HasType.lam kx body
    refine ⟨_,op,?_⟩
    intro g i v fn arg
    obtain ⟨q,h,_⟩ := arg
    refine ⟨instantiate t q,.app (.inst fn (F1.Boundary.typing_is_proper h)) h,?_⟩
    intro neutral
    rw [ok neutral]
    rfl

/-- Evidence carried back from a use to the head operand. -/
private def Input (u : Term) (n : Nat) (p : Ty) : Prop :=
  (∃ b, u = .lam b) ∧ F1.HasType [] (context n) u p

/-- The environment is a function of the declaration still to be
chosen. A slot whose image is a lambda can force that choice. -/
private def Slot (u : Term) (n : Nat) (g : Ty → List Ty) (i : Nat) (v : Term) : Prop :=
  redexes v = 0 ∧
  (∀ {p}, Input u n p → Ready [] (g p) (.var i) v) ∧
  ∀ {c p j}, v = .lam c → F1.HasType [] (context j) v p →
    Input u n p ∧ F1.HasType [] (g p) (.var i) p

private def Slots (u : Term) (n : Nat) (g : Ty → List Ty) (s : Nat → Term) (m : Term) :=
  ∀ i, i < freeWidth m → Slot u n g i (s i)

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

private theorem shiftSlot (h : Slot u n g i v) :
    Slot u n (fun p => bottom :: g p) (i+1) (rename Nat.succ v) := by
  refine ⟨by rw [VariableSpine.redexes_rename]; exact h.1,fun input => older (h.2.1 input),?_⟩
  intro c p j eq ht
  have back := unshift ht (Nat.le_refl _)
  cases v with
  | var | app => contradiction
  | lam b =>
    obtain ⟨chosen,lookup⟩ := h.2.2 rfl back
    exact ⟨chosen,typing_weaken_head lookup bottom⟩

private theorem under (e : Slots u n g s (.lam b)) :
    Slots u n (fun p => bottom :: g p) (lift s) b := by
  intro i lt
  cases i with
  | zero =>
    refine ⟨rfl,fun _ => ⟨_,.var rfl kb,fun _ => rfl⟩,?_⟩
    intro c p j eq
    contradiction
  | succ i => exact shiftSlot (e i (by simp only [freeWidth]; omega))

private theorem start (nf : redexes u = 0) (su : freeWidth u ≤ n)
    (sb : freeWidth b ≤ n+1) : Slots u n (fun p => p :: context n) (one u) b := by
  intro i lt
  cases i with
  | zero =>
    refine ⟨nf,?_,?_⟩
    · rintro p ⟨⟨c,eq⟩,typed⟩
      exact ⟨p,.var rfl (F1.Boundary.typing_is_proper typed),fun ne => (ne c eq).elim⟩
    · intro c p j eq ht
      have h : F1.HasType [] (context j) (rename id u) p := by rw [rename_id]; exact ht
      exact ⟨⟨⟨c,eq⟩,unshift h su⟩,.var rfl (F1.Boundary.typing_is_proper ht)⟩
  | succ i =>
    have pos : i < n := by omega
    refine ⟨rfl,fun _ => ⟨bottom,.var (by simp [context,pos]) kb,fun _ => rfl⟩,?_⟩
    intro c p j eq
    contradiction

private theorem ordinary (e : Slots u n g s b) (chosen : Input u n p)
    (nf : redexes (subst s b) = 0) : Ready [] (g p) b (subst s b) :=
  normal b (fun i lt => (e i lt).2.1 chosen) nf

private theorem present (e : Hit c a m w) : 0 < redexes m := by
  induction e with
  | beta => change 0 < 1 + _ + _; omega
  | lam _ ih => exact ih
  | left _ ih | right _ ih => unfold redexes; omega

/-- Locate the new call. The marked step chooses the declaration.
In every unchanged branch the image is normal, so it can be typed
after making that choice. -/
private theorem followCall (b : Term) (e : Slots u n g s b) (old : redexes b = 0)
    (bound : redexes (subst s b) ≤ 1) (step : Hit c a (subst s b) w)
    (nf : redexes w = 0) : ∃ p, Input u n p ∧ Ready [] (g p) b w := by
  induction b generalizing s g w with
  | var i =>
    have seen : 0 < redexes (s i) := present step
    exact (Nat.ne_of_gt seen (e i (Nat.lt_succ_self i)).1).elim
  | lam b ih =>
    change Hit c a (.lam (subst (lift s) b)) w at step
    cases step with
    | lam t =>
      obtain ⟨p,choice,_,typed,_⟩ := ih (under e) old bound t nf
      exact ⟨p,choice,_,.lam kb typed,fun ne => (ne _ rfl).elim⟩
  | app f v l r =>
    obtain ⟨ofn,oarg,notLam⟩ := parts old
    have left : Slots u n g s f := fun i lt => e i (Nat.lt_of_lt_of_le lt (Nat.le_max_left ..))
    have right : Slots u n g s v := fun i lt => e i (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))
    change redexes (.app (subst s f) (subst s v)) ≤ 1 at bound
    change Hit c a (.app (subst s f) (subst s v)) w at step
    generalize lf : subst s f = F, rv : subst s v = V at step bound
    cases step with
    | left t =>
      subst F V
      obtain ⟨nw,nv,ne⟩ := parts nf
      obtain ⟨p,choice,op⟩ := l left ofn (by unfold redexes at bound; omega) t nw
      exact ⟨p,choice,combine op (ordinary right choice nv) ne⟩
    | right t =>
      subst F V
      obtain ⟨nf,nw,ne⟩ := parts nf
      obtain ⟨p,choice,arg⟩ := r right oarg (by unfold redexes at bound; omega) t nw
      exact ⟨p,choice,combine (ordinary left choice nf) arg ne⟩
    | beta =>
      have nav : redexes (subst s v) = 0 := by
        rw [rv]
        change 1 + redexes (.lam c) + redexes a ≤ 1 at bound
        omega
      cases f with
      | app => contradiction
      | lam d => exact (notLam d rfl).elim
      | var i =>
        obtain ⟨p,typed,applyAt⟩ := choose c a nf
        have eq : s i = .lam c := lf
        obtain ⟨choice,var⟩ := (left i (Nat.lt_succ_self i)).2.2 eq
          (j := freeWidth c) (p := p) (by rw [eq]; exact typed)
        have arg := ordinary right choice nav
        rw [rv] at arg
        exact ⟨p,choice,applyAt var arg⟩

/-- Both pieces are normal. A single redex in the substitution result
can be contracted to full normal form. The original root types in F₁.
The second contraction may even discard its normal argument. -/
theorem created (body : redexes b = 0) (arg : redexes u = 0)
    (oneRedex : redexes (inst b u) = 1) (step : Hit c a (inst b u) w)
    (nf : redexes w = 0) : F1.Typable (.app (.lam b) u) := by
  let n := max (freeWidth u) (freeWidth b)
  have e := start (n := n) (b := b) arg (Nat.le_max_left ..)
    (Nat.le_succ_of_le (Nat.le_max_right ..))
  obtain ⟨p,⟨_,hu⟩,t,hb,_⟩ := followCall b e body (Nat.le_of_eq oneRedex) step nf
  have wf : WellFormed [] (context n) := fun _ h => (List.mem_replicate.mp h).2 ▸ kb
  exact ⟨[],context n,t,trivial,wf,.app (.lam (F1.Boundary.typing_is_proper hu) hb) hu⟩

end FrontierResearch.Lowering.CriticalPositiveCall
