import FomegaCollapse

/-!
Small lower-bound groundwork for closed normal endomorphism witnesses.

The first structural case is useful independently of any size argument: a
single leading lambda whose normal body is neutral can always use the order-0
bottom type as its endotype.  This is deliberately stated for `EndAt`, not
for ordinary typability, so it does not silently turn the general minimality
question into the already-known normal-term typability theorem.
-/
namespace TLCA12.MinBound

open FomegaCollapse
open FomegaCollapse.Tm

private def bottom (V : List Kind) : Con V .star :=
  .all .star (.var .top)

private theorem bottom_fits (V : List Kind) : (bottom V).Fits 0 := by
  simp [bottom, Con.Fits, Kind.order]

-- Adapted from Xuyang Peng’s private proof in FomegaCollapse.NormalTerms.
private theorem normal_aux (m : Tm) (n : Nat) (hn : m.Normal) (hc : m.Below n) :
    ∃ A, Ranked 0 (List.replicate n (bottom [])) m A ∧
      ((∀ b, m ≠ .lam b) → ∀ B, B.Fits 0 →
        Ranked 0 (List.replicate n (bottom [])) m B) := by
  induction m generalizing n with
  | var i =>
    have ht : Ranked 0 (List.replicate n (bottom [])) (.var i) (bottom []) :=
      .var (by simp [show i < n from hc]) (bottom_fits _)
    exact ⟨_, ht, fun _ B hb => .inst B ht hb⟩
  | ap f x ih jh =>
    obtain ⟨A,ha,_⟩ := jh n hn.2.1 hc.2
    obtain ⟨_,_,hf⟩ := ih n hn.1 hc.1
    have use (B : Con [] .star) (hb : B.Fits 0) :
        Ranked 0 (List.replicate n (bottom [])) (.ap f x) B :=
      .ap (hf hn.2.2 (.arr A B) ⟨ha.fits,hb⟩) ha
    exact ⟨_, use _ (bottom_fits _), fun _ => use⟩
  | lam t ih =>
    obtain ⟨A,ha,_⟩ := ih (n+1) hn hc
    rw [List.replicate_succ] at ha
    exact ⟨_,.lam ha (bottom_fits _),fun h => (h t rfl).elim⟩

private def DLe : {k : Kind} → Spine.Dom k → Spine.Dom k → Prop
  | .star, a, b => (show Nat from a) ≤ (show Nat from b)
  | .arr _ _, f, g => ∀ x y, DLe x y → DLe (f x) (g y)

private theorem DLe.zero {k : Kind} (a : Spine.Dom k) :
    DLe (Spine.zero k) a := by
  induction k with
  | star => change 0 ≤ (show Nat from a); exact Nat.zero_le _
  | arr _ _ _ ih =>
    intro x y hxy
    exact ih (a y)

private theorem eval_mono {V : List Kind} {k : Kind}
    {a : Con V k} {ρ τ : Spine.Assignment V}
    (hρ : ∀ ⦃j⦄ (x : KVar V j), DLe (ρ x) (τ x)) :
    DLe (Spine.eval a ρ) (Spine.eval a τ) := by
  induction a with
  | var x => exact hρ x
  | ap f x ihf ihx =>
    exact ihf hρ _ _ (ihx hρ)
  | lam a ih =>
    intro x y hxy
    apply ih
    intro j z
    cases z with
    | top => exact hxy
    | old z => exact hρ z
  | arr a b iha ihb =>
    change Nat.succ (Spine.eval b ρ) ≤ Nat.succ (Spine.eval b τ)
    exact Nat.succ_le_succ (ihb hρ)
  | all j a ih =>
    apply ih
    intro k x
    cases x with
    | top => exact DLe.zero _
    | old x => exact hρ x

private theorem value_sub_ge {V W : List Kind} {a : Con V .star}
    (s : KSub V W) : Spine.value a ≤ Spine.value (a.sub s) := by
  let τ : Spine.Assignment W := Spine.zeros W
  let ρ : Spine.Assignment V := fun ⦃k⦄ x => Spine.eval (s x) τ
  have e := Spine.eval_sub a s ρ τ (by intros; rfl)
  change (show Nat from Spine.eval a (Spine.zeros V)) ≤
    (show Nat from Spine.eval (a.sub s) (Spine.zeros W))
  calc
    (show Nat from Spine.eval a (Spine.zeros V)) ≤
        (show Nat from Spine.eval a ρ) :=
      by
        simpa only [DLe] using
          (eval_mono (a := a) (ρ := Spine.zeros V) (τ := ρ)
            (by intro k x; exact DLe.zero _))
    _ = (show Nat from Spine.eval (a.sub s) τ) := e.symm
    _ = (show Nat from Spine.eval (a.sub s) (Spine.zeros W)) := rfl

/-- Follow the body of every lambda and the operator of every application.
The leaf names free variable i under the m binders on this path. -/
inductive Left : Nat → Nat → Nat → Tm → Prop where
  | here {i : Nat} : Left i 0 0 (.var i)
  | lam {i m k t} : Left (i+1) m k t → Left i (m+1) k (.lam t)
  | ap {i m k f x} : Left i m k f → Left i m (k+1) (.ap f x)

theorem balance {V : List Kind} {Γ : OCtx V} {t : Tm} {A T : Con V .star}
    {i m k : Nat} (h : Ranked r Γ t T)
    (e : Γ[i]? = some A) (l : Left i m k t) :
    Spine.value A + m ≤ Spine.value T + k := by
  induction h generalizing i m k with
  | var h _ =>
    cases l
    rw [e] at h
    cases h
    exact Nat.le_refl _
  | ap _ _ ih _ =>
    cases l with
    | ap hf =>
      have a := ih e hf
      rw [Spine.value_arr] at a
      omega
  | lam _ _ ih =>
    cases l with
    | lam ht =>
      have a := ih (i := i+1) (by exact e) ht
      rw [Spine.value_arr]
      omega
  | gen _ _ ih =>
    simpa using ih (i := i) (A := A.ren KRen.wk) (by simp [OCtx.wk,e]) l
  | inst b _ _ ih =>
    have a := ih e l
    rw [Spine.value_all] at a
    exact Nat.le_trans a (Nat.add_le_add_right (value_sub_ge (KSub.first b)) _)
  | conv _ eq _ ih =>
    rw [← Spine.value_conv eq]
    exact ih e l

/-- No normality, closure or order restrictions on the raw term. -/
theorem endBound {t : Tm} {m k : Nat} (l : Left 0 m k t)
    (h : EndAt r (.lam t)) : m ≤ k := by
  obtain ⟨_,A,g⟩ := h
  exact Nat.le_of_add_le_add_left (balance g.inv_lam (i := 0) (A := A) rfl l)

theorem no_K (r : Nat) : ¬ EndAt r (.lam (.lam (.var 1))) :=
  fun h => Nat.not_succ_le_zero _ (endBound (.lam .here) h)

theorem no_projection_3 (r : Nat) :
    ¬ EndAt r (.lam (.lam (.lam (.var 2)))) :=
  fun h => Nat.not_succ_le_zero _ (endBound (.lam (.lam .here)) h)

theorem no_projection_4 (r : Nat) :
    ¬ EndAt r (.lam (.lam (.lam (.lam (.var 3))))) :=
  fun h => Nat.not_succ_le_zero _ (endBound (.lam (.lam (.lam .here))) h)

def NoAt (d : Nat) : Tm → Prop
  | .var i => i ≠ d
  | .lam t => NoAt (d + 1) t
  | .ap f x => NoAt d f ∧ NoAt d x

private theorem no_at_below (d : Nat) {m : Tm} (hc : m.Below (d + 1))
    (hn : NoAt d m) : m.Below d := by
  induction m generalizing d with
  | var i => simp [Tm.Below, NoAt] at hc hn ⊢; omega
  | lam t ih => exact ih (d + 1) (by simpa [Tm.Below] using hc) hn
  | ap f x ihf ihx =>
    exact ⟨ihf d hc.1 hn.1, ihx d hc.2 hn.2⟩

private theorem no_at_below_zero {m : Tm} (hc : m.Below 1) (hn : NoAt 0 m) :
    m.Below 0 := no_at_below 0 hc hn

private theorem ren_closed_at (d : Nat) (r : Nat → Nat) {m : Tm} (hc : m.Below d)
    (hr : ∀ i, i < d → r i = i) :
    m.ren r = m := by
  induction m generalizing d r with
  | var i => simp [Tm.Below] at hc; simp [Tm.ren, hr i hc]
  | lam t ih =>
    simp only [Tm.ren]
    apply congrArg Tm.lam
    apply ih (d + 1) (Tm.up r)
    · simpa [Tm.Below] using hc
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [Tm.up]
        rw [hr i (by omega)]
  | ap f x ihf ihx =>
    simp only [Tm.ren]
    rw [ihf d r hc.1 hr, ihx d r hc.2 hr]

theorem unused_endAt_zero {m : Tm} (hc : (.lam m : Tm).Below 0)
    (hn : (.lam m : Tm).Normal) (hu : NoAt 0 m) :
    EndAt 0 (.lam m) := by
  change m.Below 1 at hc
  change m.Normal at hn
  have hm : m.Below 0 := no_at_below_zero hc hu
  obtain ⟨B, hb⟩ := normal_typable hm hn
  have hb' : Ranked 0 [B] m B := by
    have hren : Ranked 0 [B] (m.ren Nat.succ) B :=
      Ranked.rename (Δ := [B]) hb Nat.succ (by
        intro i T hi
        have hi' := (List.getElem?_eq_some_iff.mp hi).choose
        simp at hi'
        )
    rw [ren_closed_at 0 Nat.succ hm (by omega)] at hren
    exact hren
  exact ⟨[], B, .lam hb' hb.fits⟩

theorem neutral_endAt_zero {m : Tm} (hc : (.lam m : Tm).Below 0)
    (hn : (.lam m : Tm).Normal) (hneutral : ∀ b, m ≠ .lam b) :
    EndAt 0 (.lam m) := by
  change m.Normal at hn
  change m.Below 1 at hc
  obtain ⟨_, _, flex⟩ := normal_aux m 1 hn hc
  have hm := flex hneutral (bottom []) (bottom_fits [])
  have hm' : Ranked 0 [bottom []] m (bottom []) := by simpa using hm
  exact ⟨[], bottom [], .lam hm' (bottom_fits [])⟩


/-- A left-associated list of applications. -/
def applyArgs (f : Tm) (xs : List Tm) := xs.foldl Tm.ap f

/-- λz x₁ ... xₘ. z u₁ ... uₖ in the inner de Bruijn scope. -/
def spine (m : Nat) (xs : List Tm) :=
  Tm.lam (Nat.repeat Tm.lam m (applyArgs (.var m) xs))

private theorem Left.args {i m k : Nat} {f : Tm} (h : Left i m k f)
    (xs : List Tm) : Left i m (k+xs.length) (applyArgs f xs) := by
  induction xs generalizing f k with
  | nil => exact h
  | cons x xs ih =>
    simpa [applyArgs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (Left.ap (x := x) h)

private theorem Left.binders {k : Nat} {t : Tm} (m i : Nat) (h : Left (i+m) 0 k t) :
    Left i m k (Nat.repeat Tm.lam m t) := by
  induction m generalizing i with
  | zero => exact h
  | succ m ih =>
    apply Left.lam
    apply ih
    rwa [Nat.add_assoc,Nat.add_comm 1]

theorem spineBound {m r : Nat} {xs : List Tm} (h : EndAt r (spine m xs)) :
    m ≤ xs.length := by
  apply endBound _ h
  apply Left.binders
  simpa only [Nat.zero_add] using (Left.here (i := m)).args xs

private def receiver : Nat → Con [] .star
  | 0 => bottom []
  | m+1 => .arr (bottom []) (receiver m)

private theorem fits (n : Nat) : (receiver n).Fits 0 := by
  induction n with
  | zero => exact bottom_fits _
  | succ n ih => exact ⟨bottom_fits _,ih⟩

private theorem run {Γ : OCtx []} {xs : List Tm} {f : Tm} {m : Nat}
    (op : Ranked 0 Γ f (receiver m)) (num : m ≤ xs.length)
    (arg : ∀ u ∈ xs, Ranked 0 Γ u (bottom [])) :
    Ranked 0 Γ (applyArgs f xs) (bottom []) := by
  induction xs generalizing f m with
  | nil =>
    have : m = 0 := Nat.eq_zero_of_le_zero num
    subst m
    exact op
  | cons u xs ih =>
    have a := arg u List.mem_cons_self
    have b := fun x h => arg x (List.mem_cons_of_mem _ h)
    cases m with
    | zero =>
      have g : Ranked 0 Γ f (.arr (bottom []) (bottom [])) :=
        .inst _ op ⟨bottom_fits _,bottom_fits _⟩
      exact ih (m := 0) (.ap g a) (Nat.zero_le _) b
    | succ m =>
      exact ih (m := m) (.ap op a) (Nat.le_of_succ_le_succ num) b

private theorem wrap {Γ : OCtx []} {t : Tm} {m : Nat}
    (h : Ranked 0 (List.replicate m (bottom []) ++ Γ) t (bottom [])) :
    Ranked 0 Γ (Nat.repeat Tm.lam m t) (receiver m) := by
  induction m generalizing Γ with
  | zero => exact h
  | succ m ih =>
    apply Ranked.lam _ (bottom_fits _)
    apply ih
    rwa [List.replicate_succ',List.append_assoc] at h

/-- If none of the arguments mentions z and all are neutral normal terms,
the order-independent obstruction is complete, with no size restriction. -/
theorem spine_iff {m : Nat} {xs : List Tm} (r : Nat)
    (args : ∀ u ∈ xs, u.Below m ∧ u.Normal ∧ ∀ b, u ≠ .lam b) :
    EndAt r (spine m xs) ↔ m ≤ xs.length := by
  refine ⟨spineBound,fun n => EndAt.mono (i := 0) ?_ (Nat.zero_le _)⟩
  refine ⟨[],receiver m,.lam (wrap ?_) (fits m)⟩
  have init : Ranked 0 (List.replicate m (bottom []) ++ [receiver m])
      (.var m) (receiver m) := .var (by rw [List.getElem?_append_right] <;> simp) (fits m)
  apply run init n
  intro u hu
  obtain ⟨scope,norm,head⟩ := args u hu
  obtain ⟨_,_,body⟩ := normal_aux u m norm scope
  have ready := body head _ (bottom_fits [])
  have f := ready.rename (Δ := List.replicate m (bottom []) ++ [receiver m]) id
    (fun i _ h => by
      change (_ ++ _)[i]? = _
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
      exact h)
  rwa [ren_closed_at m id scope (fun _ _ => rfl)] at f

end TLCA12.MinBound
