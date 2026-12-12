import FrontierResearch.Lowering.PairResult

/-! Keep the type of the final neutral result selectable even after
a first-round substitution duplicates the operand. -/
namespace FrontierResearch.Lowering.PairFlexible
open RoundPairTyping (Head Good fresh extendTypes dev_rename good_app good_lam)
open RoundPairScope (fresh_good)
open RoundPairSupport (support good_beta)
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)
open CriticalDemands (context)
open PairResult (scheme slots code result raised)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private def Gives (e : Nat → Ty) (w : Term) (p : Ty) :=
  p = scheme e w ∨ ∃ i, w = .var i ∧ p = e i

private def Env (d : List Kind) (g : List Ty) (e : Nat → Ty) (s : Nat → Term) (m : Term) :=
  ∀ i, 0 < occurrences i m → ∃ p w, g[i]? = some p ∧ F1.HasKind d p .star ∧
    Develop (s i) w ∧ redexes w = 0 ∧ Gives e w p

private theorem shift (fit : Gives e w p) :
    Gives (raised e) w (p.rename Nat.succ) := by
  rcases fit with rfl|⟨i,rfl,rfl⟩
  · left
    have eq := PairResult.move w id Nat.succ (e := e) (f := raised e)
      (fun i => rfl) PairResult.raised_eq
    rw [rename_id] at eq
    exact eq.symm
  · exact .inr ⟨i,rfl,rfl⟩

private theorem raise_env (env : Env d g e s b) :
    Env (.star :: d) (g.map (Ty.rename Nat.succ)) (raised e) s b := by
  intro i use
  obtain ⟨p,w,look,kp,dev,nf,fit⟩ := env i use
  exact ⟨_,w,Finite.map_getElem? (Ty.rename Nat.succ) look,
    F1.Boundary.kind_rename kp (fun {_ _} h => by simpa using h),dev,nf,shift fit⟩

private theorem under (env : Env d g e s (.lam b)) (kt : F1.HasKind d t .star) :
    Env d (t :: g) (extendTypes t e) (lift s) b := by
  rintro (_|i) use
  · exact ⟨_,.var 0,rfl,kt,.var 0,rfl,.inr ⟨0,rfl,rfl⟩⟩
  obtain ⟨p,w,look,kp,dev,nf,fit⟩ := env i use
  refine ⟨p,rename Nat.succ w,look,kp,dev_rename dev Nat.succ,
    by rwa [VariableSpine.redexes_rename],?_⟩
  rcases fit with rfl|⟨j,rfl,rfl⟩
  · left
    have eq := PairResult.move w Nat.succ id (e := e) (f := extendTypes t e)
      (fun j => (PairType.rename_id_ty _).symm) (by simp [PairType.rename_id_ty])
    rw [PairType.rename_id_ty] at eq
    exact eq.symm
  · exact .inr ⟨j+1,rfl,rfl⟩

private theorem lookup (val : F1.HasType d g m p) (fit : Gives e w p)
    (kz : F1.HasKind d z .star) : F1.HasType d g m (result e z w) := by
  rcases fit with rfl|⟨i,rfl,rfl⟩
  · rw [PairResult.specialize]
    exact .inst val kz
  · change F1.HasType d g m (slots e z i)
    unfold slots
    split
    · next h => rw [h] at val; exact .inst val kz
    · exact val

private def At (d : List Kind) (g : List Ty) (e : Nat → Ty) (m w : Term) :=
  ∀ {z}, F1.HasKind d z .star → F1.HasType d g m (result e z w)

private theorem use_arrow (fn : At d g e f (.lam c))
    (arg : At d g e u a) (safe : calls 0 c = true → Head e a)
    (kz : F1.HasKind d z .star) : F1.HasType d g (.app f u) (result e z (inst c a)) := by
  have val := fn kz
  unfold result at val
  rw [code] at val
  split at val
  · next hit =>
    have ne := safe hit
    have v := arg kb
    rw [PairResult.head ne] at v
    rw [PairResult.active ne]
    exact .app val v
  · rw [PairResult.passive]
    exact .app (.inst val (F1.Boundary.typing_is_proper (arg kz))) (arg kz)

private theorem finish_app
    (l : ∀ {v}, Develop F v → Good e v → At d g e f v)
    (r : ∀ {v}, Develop U v → Good e v → At d g e u v)
    (dev : Develop (.app F U) w) (ok : Good e w) : At d g e (.app f u) w := by
  intro z kz
  cases dev with
  | app fn arg =>
    obtain ⟨gl,gr,head⟩ := good_app ok
    have hf := l fn gl kb
    rw [PairResult.head head] at hf
    have hu := r arg gr kb
    exact .app (.inst hf (.arr (F1.Boundary.typing_is_proper hu) kz)) hu
  | @beta b B a A fn arg used =>
    obtain ⟨gb,ga,call⟩ := good_beta ok used
    have gl : Good e (.lam B) := ⟨gb.1,fun i x => gb.2 (i+1) x⟩
    exact use_arrow (l (.lam fn) gl) (r arg ga) call kz

private def Route (m n : Term) :=
  ∀ {d g e s w}, Env d g e s m → Develop (subst s n) w → Good e w → At d g e m w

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
  have bound : i < freeWidth m :=
    Nat.lt_of_not_ge (fun far => (Nat.ne_of_gt use) (OneUnusedSplice.no_far_use m i far))
  exact ⟨bottom,.var i,by simp [context,bound],kb,.var i,rfl,.inr ⟨i,rfl,rfl⟩⟩

private theorem restore (dev : Develop m n) : Route m n := by
  induction dev with
  | var i =>
    intro d g e s w env second ok z kz
    obtain ⟨p,v,look,kp,step,nv,fit⟩ := env i (by simp [occurrences])
    have unique : some v = some w :=
      (NormalHead.normalDevelopment_complete step nv).symm.trans
        (NormalHead.normalDevelopment_complete second ok.1)
    cases Option.some.inj unique
    exact lookup (.var look kp) fit kz
  | @lam b B _ ih =>
    intro d g e s w env second ok z kz
    change Develop (.lam (subst (lift s) B)) w at second
    cases second with
    | @lam _ c inner =>
      unfold result
      rw [code]
      cases test : calls 0 c with
      | false =>
        have shifted : F1.HasKind (.star :: d) (z.rename Nat.succ) .star :=
          F1.Boundary.kind_rename kz (fun {_ _} h => by simpa using h)
        have h := ih (under (raise_env env) (.var rfl)) inner (fresh_good ok test) shifted
        unfold result at h
        rw [show extendTypes (.var 0) (raised e) = fresh e from rfl,PairResult.protect] at h
        exact .gen (.lam (.var rfl) h)
      | true =>
        have h := ih (under env kb) inner (good_lam ok) kz
        unfold result at h
        rw [PairResult.bind] at h
        exact .lam kb h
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
    have arg : Env d g e s u := fun i use => env i (by simp only [occurrences]; omega)
    have up : Good (raised e) v := by
      refine ⟨good.1,?_⟩
      intro i hit
      unfold raised
      rw [good.2 i hit]
      rfl
    have hp : F1.HasType d g u (scheme e v) :=
      .gen (r (raise_env arg) sub up (.var rfl))
    have kp := F1.Boundary.typing_is_proper hp
    have body : Env d (scheme e v :: g) e (extend (subst s U) s) b := by
      rintro (_|i) use
      · exact ⟨_,v,rfl,kp,sub,good.1,.inl rfl⟩
      · exact env i (by simp only [occurrences]; omega)
    rw [under_substitution] at second
    intro z kz
    exact .app (.lam kp (l body second ok kz)) hp

theorem typing (first : Develop m n) (second : Develop n w) (nf : redexes w = 0)
    (width : freeWidth m ≤ k) :
    F1.HasType [] (context k) m (scheme (fun _ => bottom) w) := by
  have eq : subst Term.var n = n := (VariableSpine.subst_vars n id).trans (rename_id n)
  have up := raise_env (begin_env m)
  have good : Good (raised (fun _ => bottom)) w := ⟨nf,fun _ _ => rfl⟩
  have val : F1.HasType [] (context (freeWidth m)) m (scheme (fun _ => bottom) w) :=
    .gen (restore first up (w := w) (by rwa [eq]) good (.var rfl))
  exact FreeOperand.grow val width

end FrontierResearch.Lowering.PairFlexible
