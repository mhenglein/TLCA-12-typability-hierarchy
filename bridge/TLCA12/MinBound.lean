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

private theorem var_value {V : List Kind} {Γ : OCtx V} {i : Nat}
    {A T : Con V .star} (h : Ranked r Γ (.var i) T)
    (e : Γ[i]? = some A) : Spine.value A ≤ Spine.value T := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ =>
    cases he
    rw [e] at hx
    cases hx
    exact Nat.le_refl _
  | gen _ _ ih =>
    have h' := ih (A := A.ren KRen.wk) (by simp [OCtx.wk, e]) he
    simpa only [Spine.value_all, Spine.value_ren] using h'
  | @inst V₁ Γ₁ t₁ i₁ a₁ b₁ ht₁ hb₁ ih =>
    have hs := value_sub_ge (V := i₁ :: V₁) (W := V₁)
      (a := a₁) (KSub.first b₁)
    exact Nat.le_trans (ih e he) (by
      simpa only [Spine.value_all, Con.openAt] using hs)
  | conv _ hc _ ih =>
    exact Nat.le_trans (ih e he) (Nat.le_of_eq (Spine.value_conv hc))

private theorem opening_value {V : List Kind} {Γ : OCtx V} {r : Nat} {t : Tm}
    {A : Con V .star} (h : Ranked.Body r t Γ A) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star),
      P.Fits r ∧ Ranked.Domain r P A ∧
        Ranked r (P :: Γ.map (Con.ren ρ)) t Q ∧
          Spine.value A = Spine.value Q + 1 := by
  induction h with
  | @arr V Γ _ A B e ha hb =>
    let ρ : KRen V V := fun ⦃_⦄ y => y
    have hid : @Con.ren V V .star ρ = id := by
      funext U
      rw [Con.ren_eq_sub]
      exact U.sub_id
    refine ⟨V, ρ, A, B, ha,
      .arr e KSub.identity (fun ⦃_⦄ _ h => h) ?_, ?_, ?_⟩
    · rw [Con.sub_id]
      exact .refl _
    · rwa [hid, List.map_id]
    · exact Spine.value_conv e
  | all e _ _ ih =>
    obtain ⟨Z, ρ, P, Q, hP, hD, ht, hv⟩ := ih
    refine ⟨Z, (fun ⦃_⦄ x => ρ (.old x)), P, Q, hP, .all e hD, ?_, ?_⟩
    · simpa only [OCtx.wk, List.map_map, Function.comp_def, Con.ren_ren, KRen.wk] using ht
    · rw [Spine.value_conv e, Spine.value_all, hv]

private def NoAt (d : Nat) : Tm → Prop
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

private theorem unused_endAt_zero {m : Tm} (hc : (.lam m : Tm).Below 0)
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

theorem no_projection_3 (r : Nat) :
    ¬ EndAt r (.lam (.lam (.lam (.var 2)))) := by
  rintro ⟨V, A, h⟩
  have h₁ : Ranked r [A] (.lam (.lam (.var 2))) A := h.inv_lam
  obtain ⟨W, ρ, P, Q, hP, hD, h₂, e₂⟩ := opening_value h₁.body
  obtain ⟨Z, σ, R, S, hR, hD', h₃, e₃⟩ := opening_value h₂.body
  have hlow := var_value (A := Con.ren σ (Con.ren ρ A)) h₃ (by simp)
  have hlow' : Spine.value A ≤ Spine.value S := by
    simpa only [Spine.value_ren] using hlow
  omega

theorem no_projection_4 (r : Nat) :
    ¬ EndAt r (.lam (.lam (.lam (.lam (.var 3))))) := by
  rintro ⟨V, A, h⟩
  have h₁ : Ranked r [A] (.lam (.lam (.lam (.var 3)))) A := h.inv_lam
  obtain ⟨W, ρ, P, Q, hP, hD, h₂, e₂⟩ := opening_value h₁.body
  obtain ⟨Z, σ, R, S, hR, hD', h₃, e₃⟩ := opening_value h₂.body
  obtain ⟨U, τ, X, Y, hX, hD'', h₄, e₄⟩ := opening_value h₃.body
  have hlow := var_value (A := Con.ren τ (Con.ren σ (Con.ren ρ A))) h₄ (by simp)
  have hlow' : Spine.value A ≤ Spine.value Y := by
    simpa only [Spine.value_ren] using hlow
  omega

theorem no_K (r : Nat) : ¬ EndAt r (.lam (.lam (.var 1))) := by
  rintro ⟨V, A, h⟩
  have hb : Ranked r [A] (.lam (.var 1)) A := h.inv_lam
  obtain ⟨W, ρ, P, Q, hP, hD, hvb, hv⟩ := opening_value hb.body
  have hlow := var_value (A := Con.ren ρ A) hvb (by simp)
  have hlow' : Spine.value A ≤ Spine.value Q := by
    simpa only [Spine.value_ren] using hlow
  omega

theorem neutral_endAt_zero {m : Tm} (hc : (.lam m : Tm).Below 0)
    (hn : (.lam m : Tm).Normal) (hneutral : ∀ b, m ≠ .lam b) :
    EndAt 0 (.lam m) := by
  change m.Normal at hn
  change m.Below 1 at hc
  obtain ⟨_, _, flex⟩ := normal_aux m 1 hn hc
  have hm := flex hneutral (bottom []) (bottom_fits [])
  have hm' : Ranked 0 [bottom []] m (bottom []) := by simpa using hm
  exact ⟨[], bottom [], .lam hm' (bottom_fits [])⟩

end TLCA12.MinBound
