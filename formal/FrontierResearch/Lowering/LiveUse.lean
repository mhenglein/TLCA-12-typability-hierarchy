import FrontierResearch.Lowering.LiveTypes

/-! Eliminate the first arrow of a stored scheme. Only the function and
argument before contraction are typed. The result test sees the endpoint. -/
namespace FrontierResearch.Lowering.LiveUse
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role LiveTypes

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem arrow_info (h : role z e m = arrow) (res : Result z e t x m p) :
    p = .arr x (call z e t m) ∧ yieldTy z (call z e t m) = call z e t m := by
  cases m with
  | lam => contradiction
  | app f u => exact (not_arrow z _ h).elim
  | var i =>
    change e i = arrow at h
    simp only [Result,h,slot] at res
    cases z <;> simp [call,h,yieldTy] at res ⊢ <;> exact res

private theorem free_call (h : role z e m = free) : call z e t m = bottom := by
  cases m with
  | lam | app => rfl
  | var i => simp [call,show e i = free from h]

theorem apply_neutral (fn : F1.HasType d g f p) (arg : F1.HasType d g u q)
    (hf : Result z e t x F p) (hu : Result z e t x U q)
    (ok : Can (role z e F) (role z e U)) :
    F1.HasType d g (.app f u) (call z e t F) := by
  rcases ok with cold|⟨hot,cold⟩
  · rw [free_call cold]
    rw [from_free cold hf] at fn
    exact .app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
  · rw [(arrow_info hot hf).1] at fn
    rw [from_free cold hu] at arg
    cases F1.Boundary.typing_is_proper fn with
    | arr kx _ => exact .app fn (.inst arg kx)

private theorem prepare (kx : F1.HasKind d x .star)
    (arg : F1.HasType d g u q) (res : Result z e t x a q)
    (ne : role z e a ≠ fixed) :
    F1.HasKind d (call z e t a) .star ∧
    F1.HasType d g u (.arr x (call z e t a)) ∧
    yieldTy z (call z e t a) = call z e t a := by
  cases h : role z e a with
  | fixed => contradiction
  | free =>
    rw [from_free h res] at arg
    rw [free_call h]
    exact ⟨kb,.inst arg (.arr kx kb),by cases z <;> rfl⟩
  | arrow =>
    obtain ⟨rfl,eq⟩ := arrow_info h res
    cases F1.Boundary.typing_is_proper arg with
    | arr _ kr => exact ⟨kr,arg,eq⟩

private theorem drop (p t : Ty) : instantiate (p.rename Nat.succ) t = p := by
  unfold instantiate
  rw [ConversionCore.tySR]
  exact ConversionCore.tyIdentity p

private theorem mark_inst (x : Ty) (eq : yieldTy z y = y) :
    instantiate (mark z x) y = .arr x y := by
  change Ty.arr (instantiate (x.rename Nat.succ) y) (instantiate (yieldTy z (.var 0)) y) = _
  rw [drop]
  cases z <;> exact congrArg (Ty.arr x) eq

private theorem poly (res : Result z (add mode e) (fresh t) (x.rename Nat.succ) c r)
    (direct : c = .var 0 → Result z e t x a (instantiate r y))
    (head : BatchSpec.Once 0 c → instantiate (call z (add mode e) (fresh t) (.var 0)) y =
      call z e t a) :
    Result z e t x (inst c a) (instantiate r y) := by
  cases c with
  | lam => trivial
  | var i =>
    cases i with
    | zero => exact direct rfl
    | succ i =>
      change r = slot z (x.rename Nat.succ) (e i) ((t i).rename Nat.succ) at res
      subst r
      change instantiate _ y = slot z x (e i) (t i)
      cases e i <;> cases z <;> simp [slot,yieldTy,show ∀ u v,
        instantiate (.arr u v) y = .arr (instantiate u y) (instantiate v y) from fun u v => rfl,drop] <;> rfl
  | app f b =>
    change r = call z (add mode e) (fresh t) f at res
    subst r
    cases f with
    | app | lam => rfl
    | var i =>
      cases i with
      | zero => exact head ⟨b,rfl⟩
      | succ i =>
        change instantiate (call z (add mode e) (fresh t) (.var (i+1))) y = call z e t (.var i)
        change instantiate (if e i = arrow then yieldTy z ((t i).rename Nat.succ) else bottom) y =
          (if e i = arrow then yieldTy z (t i) else bottom)
        by_cases h : e i = arrow
        · rw [if_pos h,if_pos h]
          cases z
          · exact drop (t i) y
          · rfl
        · rw [if_neg h,if_neg h]; rfl

private theorem cold (res : Result z (add free e) (add bottom t) x c r)
    (h : role z e a = free) (ha : Result z e t x a q) : Result z e t x (inst c a) r := by
  cases c with
  | lam => trivial
  | var i =>
    cases i with
    | succ => exact res
    | zero =>
      change r = bottom at res
      subst r
      rw [from_free h ha] at ha
      exact ha
  | app f u =>
    change r = call z (add free e) (add bottom t) f at res
    subst r
    cases f with
    | app | lam => rfl
    | var i =>
      cases i with
      | zero => exact (free_call h).symm
      | succ => rfl

/-- The three possible domains cover every input allowed by substitution.
On the marked branch, an ordinary input chooses the result ⊥. -/
theorem apply_scheme (kx : F1.HasKind d x .star)
    (fn : F1.HasType d g f p) (arg : F1.HasType d g u q)
    (scheme : Scheme z e t x c p) (ha : Result z e t x a q)
    (ok : Good z (add (role z e a) e) c) :
    ∃ r, F1.HasType d g (.app f u) r ∧ Result z e t x (inst c a) r := by
  rcases scheme with ⟨good,r,rfl,res⟩|⟨no,⟨_,r,rfl,res⟩|⟨stop,r,rfl,res⟩⟩
  · have instFn := F1.HasType.inst fn (F1.Boundary.typing_is_proper arg)
    refine ⟨_,.app instFn arg,poly (y := q) res ?_ ?_⟩
    · rintro rfl
      change r = .var 0 at res
      subst r
      exact ha
    · rintro ⟨v,rfl⟩
      have bad : Can fixed (role z (add fixed e) v) := good.2.2
      simp [Can] at bad
  · have ne : role z e a ≠ fixed := by intro h; rw [h] at ok; exact no ok
    obtain ⟨ky,val,eq⟩ := prepare kx arg ha ne
    have instFn := F1.HasType.inst fn ky
    change F1.HasType d g f (.arr (instantiate (mark z x) (call z e t a))
      (instantiate r (call z e t a))) at instFn
    rw [mark_inst x eq] at instFn
    refine ⟨_,.app instFn val,poly (y := call z e t a) res ?_ ?_⟩
    · rintro rfl; exact (no trivial).elim
    · intro _
      cases z <;> exact eq
  · have h : role z e a = free := by
      cases test : role z e a with
      | free => rfl
      | fixed => rw [test] at ok; exact (no ok).elim
      | arrow => rw [test] at ok; exact (stop ok).elim
    have result := cold res h ha
    rw [from_free h ha] at arg
    exact ⟨r,.app fn arg,result⟩

end FrontierResearch.Lowering.LiveUse
