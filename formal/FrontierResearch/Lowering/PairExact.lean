import FrontierResearch.Lowering.PairType

/-! Type any two-round source by inspecting only its normal endpoint.
The intermediate term does not determine the result type. -/
namespace FrontierResearch.Lowering.PairExact
open RoundPairTyping (Head Good fresh extendTypes dev_rename good_app good_lam)
open RoundPairScope (fresh_good)
open RoundPairSupport (support good_beta)
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)
open CriticalDemands (context)
open PairType (code canonical)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private def Env (d : List Kind) (g : List Ty) (e : Nat → Ty) (s : Nat → Term) (m : Term) :=
  ∀ i, 0 < occurrences i m → ∃ w, g[i]? = some (code e w) ∧ F1.HasKind d (code e w) .star ∧
    Develop (s i) w ∧ redexes w = 0

private theorem under_bottom (env : Env d g e s (.lam b)) :
    Env d (bottom :: g) (extendTypes bottom e) (lift s) b := by
  rintro (_|i) use
  · exact ⟨.var 0,rfl,kb,.var 0,rfl⟩
  obtain ⟨w,look,kp,dev,nf⟩ := env i use
  refine ⟨rename Nat.succ w,?_⟩
  have eq : code (extendTypes bottom e) (rename Nat.succ w) = code e w := by
    rw [PairType.rename_code w Nat.succ id (v := e),PairType.rename_id_ty]
    exact fun j => (PairType.rename_id_ty _).symm
  rw [eq,VariableSpine.redexes_rename]
  exact ⟨look,kp,dev_rename dev Nat.succ,nf⟩

private theorem under_fresh (env : Env d g e s (.lam b)) :
    Env (.star :: d) (.var 0 :: g.map (Ty.rename Nat.succ)) (fresh e) (lift s) b := by
  rintro (_|i) use
  · exact ⟨.var 0,rfl,.var rfl,.var 0,rfl⟩
  obtain ⟨w,look,kp,dev,nf⟩ := env i use
  refine ⟨rename Nat.succ w,?_⟩
  rw [PairType.rename_code w Nat.succ Nat.succ (v := e) (fun j => rfl),
    VariableSpine.redexes_rename]
  exact ⟨Finite.map_getElem? (Ty.rename Nat.succ) look,
    F1.Boundary.kind_rename kp (fun {_ _} h => by simpa using h),dev_rename dev Nat.succ,nf⟩

private theorem use_arrow (fn : F1.HasType d g f (code e (.lam c)))
    (arg : F1.HasType d g u (code e a)) (safe : calls 0 c = true → Head e a) :
    F1.HasType d g (.app f u) (code e (inst c a)) := by
  rw [code] at fn
  split at fn
  · next hit =>
    have ne := safe hit
    rw [PairType.active ne]
    rw [PairType.head ne] at arg
    exact .app fn arg
  · rw [PairType.passive]
    exact .app (.inst fn (F1.Boundary.typing_is_proper arg)) arg

private theorem finish_app
    (l : ∀ {v}, Develop F v → Good e v → F1.HasType d g f (code e v))
    (r : ∀ {v}, Develop U v → Good e v → F1.HasType d g u (code e v))
    (dev : Develop (.app F U) w) (ok : Good e w) :
    F1.HasType d g (.app f u) (code e w) := by
  cases dev with
  | app fn arg =>
    obtain ⟨gl,gr,head⟩ := good_app ok
    have hf := l fn gl
    rw [PairType.head head] at hf
    have hu := r arg gr
    exact .app (.inst hf (.arr (F1.Boundary.typing_is_proper hu) kb)) hu
  | @beta b B a A fn arg used =>
    obtain ⟨gb,ga,call⟩ := good_beta ok used
    have gl : Good e (.lam B) := ⟨gb.1,fun i x => gb.2 (i+1) x⟩
    exact use_arrow (l (.lam fn) gl) (r arg ga) call

private def Route (m n : Term) :=
  ∀ {d g e s w}, Env d g e s m → Develop (subst s n) w →
    Good e w → F1.HasType d g m (code e w)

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
  exact ⟨.var i,by simp [context,code,bound],kb,.var i,rfl⟩

private theorem restore (dev : Develop m n) : Route m n := by
  induction dev with
  | var i =>
    intro d g e s w env second ok
    obtain ⟨v,look,kp,step,nv⟩ := env i (by simp [occurrences])
    have unique : some v = some w :=
      (NormalHead.normalDevelopment_complete step nv).symm.trans
        (NormalHead.normalDevelopment_complete second ok.1)
    cases Option.some.inj unique
    exact .var look kp
  | @lam b B _ ih =>
    intro d g e s w env second ok
    change Develop (.lam (subst (lift s) B)) w at second
    cases second with
    | @lam _ c inner =>
      rw [code]
      cases test : calls 0 c with
      | false => exact .gen (.lam (.var rfl) (ih (under_fresh env) inner (fresh_good ok test)))
      | true => exact .lam kb (ih (under_bottom env) inner (good_lam ok))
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
    have hp := r (s := s) (fun i use => env i (by simp only [occurrences]; omega)) sub good
    have kp := F1.Boundary.typing_is_proper hp
    have body : Env d (code e v :: g) e (extend (subst s U) s) b := by
      rintro (_|i) use
      · exact ⟨v,rfl,kp,sub,good.1⟩
      · exact env i (by simp only [occurrences]; omega)
    rw [under_substitution] at second
    exact .app (.lam kp (l body second ok)) hp

/-- The original term receives the type calculated from the normal
endpoint alone, including all outer parameters and their dependencies. -/
theorem typing (first : Develop m n) (second : Develop n w) (nf : redexes w = 0)
    (width : freeWidth m ≤ k) : F1.HasType [] (context k) m (canonical w) := by
  have eq : subst Term.var n = n := (VariableSpine.subst_vars n id).trans (rename_id n)
  exact FreeOperand.grow (restore first (begin_env m) (w := w) (by rwa [eq]) ⟨nf,by simp⟩) width

end FrontierResearch.Lowering.PairExact
