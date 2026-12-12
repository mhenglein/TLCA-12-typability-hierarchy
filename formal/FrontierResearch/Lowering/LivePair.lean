import FrontierResearch.Lowering.LiveUse

/-! A two-round typing theorem retaining marked operators. The first
round may copy a lambda that is called on different inputs in the last. -/
namespace FrontierResearch.Lowering.LivePair
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role LiveTypes

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem lifted (h : F1.HasKind d x .star) :
    F1.HasKind (.star :: d) (x.rename Nat.succ) .star :=
  F1.Boundary.kind_rename h (fun {_ _} q => by simpa using q)

private theorem marked (z : Bool) (h : F1.HasKind d x .star) :
    F1.HasKind (.star :: d) (mark z x) .star := by
  cases z
  · exact .arr (lifted h) (.var rfl)
  · exact .arr (lifted h) kb

private def Env (d : List Kind) (g : List Ty) (z : Bool) (e : Nat → Role)
    (t : Nat → Ty) (x : Ty) (s : Nat → Term) (m : Term) : Prop :=
  ∀ i, 0 < occurrences i m → ∃ p w, g[i]? = some p ∧ F1.HasKind d p .star ∧
    Develop (s i) w ∧ redexes w = 0 ∧ Fits z e t x (s i) w p

private theorem up (h : Env d g z e t x s m) :
    Env (.star :: d) (g.map (Ty.rename Nat.succ)) z e (raise t) (x.rename Nat.succ) s m := by
  intro i use
  obtain ⟨p,w,look,kp,dev,nf,fit⟩ := h i use
  refine ⟨_,w,Finite.map_getElem? (Ty.rename Nat.succ) look,lifted kp,dev,nf,?_⟩
  have f := move fit id Nat.succ (f := e) (s := raise t) (fun _ => rfl) (fun _ => rfl)
  rw [rename_id,rename_id] at f
  exact f

private theorem under (h : Env d g z e t x s (.lam m))
    (k : F1.HasKind d (slot z x r y) .star) :
    Env d (slot z x r y :: g) z (add r e) (add y t) x (lift s) m := by
  rintro (_|i) use
  · exact ⟨_,.var 0,rfl,k,.var 0,rfl,rfl,by simp [lift]⟩
  obtain ⟨p,w,look,kp,dev,nf,fit⟩ := h i use
  refine ⟨p,rename Nat.succ w,look,kp,RoundPairTyping.dev_rename dev _,
    by rwa [VariableSpine.redexes_rename],?_⟩
  have f := move fit Nat.succ id (f := add r e) (s := add y t) (fun _ => rfl)
    (fun j => (PairType.rename_id_ty _).symm)
  rw [PairType.rename_id_ty,PairType.rename_id_ty] at f
  exact f

private def Typed (d : List Kind) (g : List Ty) (z : Bool) (e : Nat → Role)
    (t : Nat → Ty) (x : Ty) (m n w : Term) :=
  ∃ p, F1.HasType d g m p ∧ Fits z e t x n w p

private theorem finish_app (kx : F1.HasKind d x .star)
    (l : ∀ {v}, Develop F v → Good z e v → Typed d g z e t x f F v)
    (r : ∀ {v}, Develop U v → Good z e v → Typed d g z e t x u U v)
    (dev : Develop (.app F U) w) (ok : Good z e w) :
    Typed d g z e t x (.app f u) (.app F U) w := by
  cases dev with
  | app fn arg =>
    obtain ⟨gl,gr,can⟩ := ok
    obtain ⟨p,hf,fit⟩ := l fn gl
    obtain ⟨q,hu,val⟩ := r arg gr
    exact ⟨_,LiveUse.apply_neutral hf hu fit.1 val.1 can,rfl,by simp⟩
  | beta fn arg used =>
    obtain ⟨gl,gr,allowed⟩ := LiveRoles.beta ok used
    obtain ⟨p,hf,fit⟩ := l (.lam fn) gl
    obtain ⟨q,hu,val⟩ := r arg gr
    obtain ⟨res,app,check⟩ := LiveUse.apply_scheme kx hf hu (fit.2 _ _ rfl rfl) val.1 allowed
    exact ⟨res,app,check,by simp⟩

private def Route (m n : Term) : Prop :=
  ∀ {d g z e t x s w}, F1.HasKind d x .star → Env d g z e t x s m →
    Develop (subst s n) w → Good z e w → Typed d g z e t x m (subst s n) w

private theorem substitute (s : Nat → Term) (b u : Term) :
    subst s (inst b u) = subst (add (subst s u) s) b := by
  simp only [inst,TermCandidates.subst_subst]
  congr 1
  funext i
  cases i <;> rfl

private theorem restore (dev : Develop m n) : Route m n := by
  induction dev with
  | var i =>
    intro d g z e t x s w _ env second ok
    obtain ⟨p,v,look,kp,step,nv,fit⟩ := env i (by simp [occurrences])
    have unique : some v = some w :=
      (normalDevelopment_complete step nv).symm.trans (normalDevelopment_complete second (normal ok))
    cases Option.some.inj unique
    exact ⟨p,.var look kp,fit⟩
  | @lam b B _ ih =>
    intro d g z e t x s w kx env second ok
    change Develop (.lam (subst (lift s) B)) w at second
    cases second with
    | @lam _ c inner =>
      by_cases pass : Good z (add fixed e) c
      · have bind := under (up env) (r := fixed) (y := .var 0) (.var rfl)
        obtain ⟨p,hp,fit⟩ := ih (lifted kx) bind inner pass
        refine ⟨.all .star (.arr (.var 0) p),.gen (.lam (.var rfl) hp),trivial,?_⟩
        rintro _ _ _ eq
        cases Term.lam.inj eq
        exact .inl ⟨pass,p,rfl,fit.1⟩
      by_cases hot : Good z (add arrow e) c
      · have bind := under (up env) (r := arrow) (y := .var 0) (marked z kx)
        obtain ⟨p,hp,fit⟩ := ih (lifted kx) bind inner hot
        refine ⟨.all .star (.arr (mark z x) p),.gen (.lam (marked z kx) hp),trivial,?_⟩
        rintro _ _ _ eq
        cases Term.lam.inj eq
        exact .inr ⟨pass,.inl ⟨hot,p,rfl,fit.1⟩⟩
      · have bind := under env (r := free) (y := bottom) kb
        obtain ⟨p,hp,fit⟩ := ih kx bind inner ok
        refine ⟨.arr bottom p,.lam kb hp,trivial,?_⟩
        rintro _ _ _ eq
        cases Term.lam.inj eq
        exact .inr ⟨pass,.inr ⟨hot,p,rfl,fit.1⟩⟩
  | app _ _ l r =>
    intro d g z e t x s w kx env second ok
    exact finish_app kx
      (fun h => l (s := s) kx (fun i use => env i (by simp only [occurrences]; omega)) h)
      (fun h => r (s := s) kx (fun i use => env i (by simp only [occurrences]; omega)) h)
      second ok
  | @beta b B u U _ _ pos l r =>
    intro d g z e t x s w kx env second ok
    rw [substitute] at second ⊢
    obtain ⟨v,sub,good⟩ := support B (add (subst s U) s) (z := z) (e := e) ⟨_,second,ok⟩ pos
    obtain ⟨p,hp,fit⟩ := r (s := s) kx
      (fun i use => env i (by simp only [occurrences]; omega)) sub good
    have kp := F1.Boundary.typing_is_proper hp
    have body : Env d (p :: g) z e t x (add (subst s U) s) b := by
      rintro (_|i) use
      · exact ⟨p,v,rfl,kp,sub,normal good,fit⟩
      · exact env i (by simp only [occurrences]; omega)
    obtain ⟨q,hq,final⟩ := l kx body second ok
    exact ⟨q,.app (.lam kp hq) hp,final⟩

/-- Type the original term under the indicated declarations. The first
image, not the original syntax, determines the extra lambda guarantee. -/
theorem typing (first : Develop m n) (second : Develop n w) (ok : Good z e w)
    (kx : F1.HasKind d x .star) (wf : WellFormed d g)
    (agrees : ∀ i, 0 < occurrences i m → g[i]? = some (slot z x (e i) (t i))) :
    ∃ p, F1.HasType d g m p ∧ Fits z e t x n w p := by
  have start : Env d g z e t x Term.var m := by
    intro i use
    have h := agrees i use
    exact ⟨_,.var i,h,wf _ (List.mem_of_getElem? h),.var i,rfl,rfl,by simp⟩
  have eq : subst Term.var n = n := (VariableSpine.subst_vars n id).trans (rename_id n)
  have h := restore first kx start (w := w) (by rwa [eq]) ok
  rw [eq] at h
  exact h

end FrontierResearch.Lowering.LivePair
