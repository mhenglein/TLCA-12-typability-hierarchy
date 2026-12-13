import TLCA12.MinBoundCut

/-!
A proof by shapes. A head that accepts every argument handles
both choices of variable in either of the first two positions.
Only mixed, right-nested applications need different declarations.
-/
namespace TLCA12.MinBoundEight
open FomegaCollapse Tm MinBound MinBoundCut

variable {V : List Kind} {Γ : OCtx V} {t u f x : Tm} {i j k r : Nat}

def Bare : Tm → Prop
  | .var _ => True
  | .lam t => Bare t
  | .ap _ _ => False

def Good (Γ : OCtx V) := ∀ A ∈ Γ, A.Fits 0

private theorem bare_two (h : t.nodes ≤ 2) : Bare t := by
  induction t with
  | var => trivial
  | lam t ih => exact ih (by simp [Tm.nodes] at h; omega)
  | ap f x =>
    have := nodes_pos f
    have := nodes_pos x
    simp only [Tm.nodes] at h
    omega

/-- Any string of abstractions ending in a variable can be typed
in every fitting context of sufficient length. -/
theorem projection (b : Bare t) (hc : t.Below Γ.length) (ok : Good Γ) :
    ∃ A, Ranked 0 Γ t A := by
  induction t generalizing Γ with
  | var i =>
    have e := List.getElem?_eq_getElem (show i < Γ.length from hc)
    exact ⟨_,.var e (ok _ (List.mem_of_getElem? e))⟩
  | ap => exact False.elim b
  | lam t ih =>
    obtain ⟨A,a⟩ := ih (Γ := bottom V :: Γ) b hc
      (List.forall_mem_cons.mpr ⟨bottom_fits _,ok⟩)
    exact ⟨_,.lam a (bottom_fits _)⟩

def accepts (V : List Kind) : Con V .star :=
  .all .star (.arr (.var .top) (bottom _))

private theorem af (V : List Kind) : (accepts V).Fits 0 :=
  ⟨Nat.zero_le _,Nat.zero_le _,bottom_fits _⟩

private theorem feed {A : Con V .star} (g : Ranked 0 Γ f (accepts V)) (h : Ranked 0 Γ t A) :
    Ranked 0 Γ (.ap f t) (bottom V) :=
  .ap (.inst A g h.fits) h

private theorem applyBot {A : Con V .star} (g : Ranked 0 Γ f (bottom V)) (h : Ranked 0 Γ t A) :
    Ranked 0 Γ (.ap f t) (bottom V) :=
  .ap (.inst (.arr A (bottom V)) g ⟨h.fits,bottom_fits _⟩) h

def Uses (i : Nat) (t : Tm) :=
  ∀ ⦃W : List Kind⦄ (Δ : OCtx W), Δ.length = 2 → Good Δ →
    Ranked 0 Δ (.var i) (accepts W) → Ranked 0 Δ t (bottom W)

theorem accept (hi : i < 2) (h : Uses i t) : EndAt 0 (.lam (.lam t)) := by
  cases i with
  | zero =>
    let Z := (accepts []).arr (bottom [])
    have z : Z.Fits 0 := ⟨af _,bottom_fits _⟩
    have ok : Good [accepts [],Z] :=
      List.forall_mem_cons.mpr ⟨af _,List.forall_mem_cons.mpr ⟨z,by simp⟩⟩
    exact ⟨[],Z,.lam (.lam (h _ rfl ok (.var rfl (af _))) (af _)) z⟩
  | succ i =>
    have : i = 0 := by omega
    subst i
    let X : Con [.star] .star := .var .top
    have ok : Good [X,accepts [.star]] :=
      List.forall_mem_cons.mpr ⟨Nat.zero_le _,List.forall_mem_cons.mpr ⟨af _,by simp⟩⟩
    exact ⟨[],accepts [],.lam
      (.gen (.lam (h _ rfl ok (.var rfl (af _))) (Nat.zero_le _)) (Nat.zero_le _)) (af _)⟩

theorem single (hi : i < 2) (b : Bare t) (hc : t.Below 2) :
    EndAt 0 (.lam (.lam (.ap (.var i) t))) := by
  apply accept hi
  intro W Δ len ok g
  obtain ⟨_,arg⟩ := projection b (by rwa [len]) ok
  exact feed g arg

theorem double (hi : i < 2) (a : Bare t) (b : Bare u) (ct : t.Below 2) (cu : u.Below 2) :
    EndAt 0 (.lam (.lam (.ap (.ap (.var i) t) u))) := by
  apply accept hi
  intro W Δ len ok g
  obtain ⟨_,arg⟩ := projection a (by rwa [len]) ok
  obtain ⟨_,arg'⟩ := projection b (by rwa [len]) ok
  exact applyBot (feed g arg) arg'

private theorem sameHead (hi : i < 2) (hk : k < 2) :
    EndAt 0 (.lam (.lam (.ap (.var i) (.ap (.var i) (.var k))))) := by
  apply accept hi
  intro W Δ len ok g
  obtain ⟨_,arg⟩ := projection (t := .var k) trivial (by rw [len]; exact hk) ok
  exact feed g (feed g arg)

private theorem zf (hk : k < 2) :
    EndAt 0 (.lam (.lam (.ap (.var 1) (.ap (.var 0) (.var k))))) := by
  let Z := (bottom []).arr (bottom [])
  have z : Z.Fits 0 := ⟨bottom_fits _,bottom_fits _⟩
  have ok : Good [bottom [],Z] :=
    List.forall_mem_cons.mpr ⟨bottom_fits _,List.forall_mem_cons.mpr ⟨z,by simp⟩⟩
  obtain ⟨_,arg⟩ := projection (Γ := [bottom [],Z]) (t := .var k) trivial hk ok
  exact ⟨[],Z,.lam (.lam (.ap (.var rfl z)
    (applyBot (.var rfl (bottom_fits _)) arg)) (bottom_fits _)) z⟩

/-- In particular z z is legal: the outer z takes X := ⊥ → ⊥,
and the inner z takes X := ⊥. -/
private theorem fz (hk : k < 2) :
    EndAt 0 (.lam (.lam (.ap (.var 0) (.ap (.var 1) (.var k))))) := by
  let Z : Con [] .star := .all .star (.arr (.arr (.var .top) (bottom _)) (bottom _))
  let X : Con [.star] .star := .var .top
  let P := X.arr (bottom _)
  let Γ := [P,Z.ren KRen.wk]
  have z : Z.Fits 0 := ⟨Nat.zero_le _,⟨Nat.zero_le _,bottom_fits _⟩,bottom_fits _⟩
  have p : P.Fits 0 := ⟨Nat.zero_le _,bottom_fits _⟩
  have a : Ranked 0 Γ (.var 1) (Z.ren KRen.wk) := .var rfl (z.ren _)
  have b : Ranked 0 Γ (.var 0) P := .var rfl p
  have call : Ranked 0 Γ (.ap (.var 1) (.var k)) (bottom _) := by
    cases k with
    | zero => exact .ap (.inst X a (Nat.zero_le _)) b
    | succ k =>
      have : k = 0 := by omega
      subst k
      exact .ap (.inst P a p) (.inst X a (Nat.zero_le _))
  exact ⟨[],Z,.lam (.gen (.lam (.ap b (.inst X call (Nat.zero_le _))) p) (Nat.zero_le _)) z⟩

theorem nested (hi : i < 2) (hj : j < 2) (hk : k < 2) :
    EndAt 0 (.lam (.lam (.ap (.var i) (.ap (.var j) (.var k))))) := by
  by_cases eq : i = j
  · subst j; exact sameHead hi hk
  rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fz hk
  · exact zf hk

private def env (m : Nat) : OCtx [] := List.replicate m (bottom []) ++ [receiver m]

private theorem closedEnv (m : Nat) : Good (env m) := by
  intro A ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    exact bottom_fits _
  · rw [List.mem_singleton.mp h]
    exact fits _

private theorem localVar {m : Nat} (hi : i < m) :
    Ranked 0 (env m) (.var i) (bottom []) := by
  apply Ranked.var _ (bottom_fits _)
  unfold env
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

private theorem finishEnv {m : Nat} (j : Ranked 0 (env m) t (bottom [])) :
    EndAt 0 (.lam (Nat.repeat Tm.lam m t)) :=
  ⟨[],receiver m,.lam (wrap (m := m) j) (fits m)⟩

private theorem more (m : Nat) (t : Tm) :
    Nat.repeat Tm.lam m (.lam t) = Nat.repeat Tm.lam (m+1) t := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Tm.lam ih

theorem many {m : Nat} (hm : 2 ≤ m) (hc : t.Below (m+1)) (hn : t.Normal)
    (hs : t.nodes ≤ 4) (h : EndAt r (.lam (Nat.repeat Tm.lam m t))) :
    EndAt 0 (.lam (Nat.repeat Tm.lam m t)) := by
  induction t generalizing m with
  | lam t ih =>
    rw [more] at h ⊢
    exact ih (by omega) hc hn (by simp only [Tm.nodes] at hs; omega) h
  | var i =>
    change i < m+1 at hc
    by_cases hi : i = m
    · subst i
      have := spineBound (m := m) (xs := []) h
      simp only [List.length_nil] at this
      omega
    exact finishEnv (localVar (by omega))
  | ap f x =>
    have hx := nodes_pos x
    have hf := nodes_pos f
    simp only [Tm.nodes] at hs
    have b := bare_two (t := x) (by omega)
    cases f with
    | lam g => exact (hn.2.2 _ rfl).elim
    | ap g y => exact False.elim (bare_two (t := .ap g y) (by omega))
    | var i =>
      have ci : i < m+1 := hc.1
      by_cases hi : i = m
      · subst i
        have := spineBound (m := m) (xs := [x]) h
        simp only [List.length_cons,List.length_nil] at this
        omega
      obtain ⟨_,a⟩ := projection (Γ := env m) b (by simpa [env] using hc.2) (closedEnv m)
      exact finishEnv (applyBot (localVar (by omega)) a)

/-- All three variable occurrences may coincide. No enumeration assumption. -/
theorem low_lt_eight (hc : t.Below 0) (hn : t.Normal)
    (hs : t.nodes < 8) (h : EndAt r t) : EndAt 0 t := by
  obtain ⟨b,rfl⟩ := closed_lam hc hn
  cases b with
  | var i => exact neutral_endAt_zero hc hn (by simp)
  | ap f x => exact neutral_endAt_zero hc hn (by simp)
  | lam c =>
    change c.nodes + 2 < 8 at hs
    change c.Below 2 at hc
    change c.Normal at hn
    cases c with
    | var i => exact low_lt_six hc hn (by change 3 < 6; decide) h
    | lam u => exact many (m := 2) (by decide) hc hn (by simp only [Tm.nodes] at hs; omega) h
    | ap f x =>
      have hx := nodes_pos x
      simp only [Tm.nodes] at hs
      cases f with
      | lam g => exact (hn.2.2 _ rfl).elim
      | var i =>
        simp only [Tm.nodes] at hs
        cases x with
        | var j => exact single hc.1 trivial hc.2
        | lam t =>
          simp only [Tm.nodes] at hs
          exact single hc.1 (bare_two (t := t) (by omega)) hc.2
        | ap u v =>
          have := nodes_pos u
          have := nodes_pos v
          simp only [Tm.nodes] at hs
          obtain ⟨j,rfl⟩ := nodes_one (t := u) (by omega)
          obtain ⟨k,rfl⟩ := nodes_one (t := v) (by omega)
          exact nested hc.1 hc.2.1 hc.2.2
      | ap u v =>
        have := nodes_pos u
        have := nodes_pos v
        simp only [Tm.nodes] at hs
        obtain ⟨i,rfl⟩ := nodes_one (t := u) (by omega)
        obtain ⟨j,rfl⟩ := nodes_one (t := v) (by omega)
        obtain ⟨k,rfl⟩ := nodes_one (t := x) (by omega)
        exact double hc.1.1 trivial trivial hc.1.2 hc.2

end TLCA12.MinBoundEight
