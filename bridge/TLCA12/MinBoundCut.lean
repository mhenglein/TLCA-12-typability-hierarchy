import TLCA12.MinBound
import FomegaCollapse.Iteration

/-!
Quantitative consequences of the left-spine invariant.  The exact
classification in `MinBound.spine_iff` is independent of the order, and
therefore supplies a useful lower bound on any separating head spine.
-/
namespace TLCA12.MinBoundCut

open FomegaCollapse
open FomegaCollapse.Tm

private theorem nodes_pos (t : Tm) : 0 < t.nodes := by
  induction t <;> simp [Tm.nodes] <;> omega

private theorem applyArgs_nodes (f : Tm) (xs : List Tm) :
    f.nodes + 2 * xs.length ≤ (TLCA12.MinBound.applyArgs f xs).nodes := by
  induction xs generalizing f with
  | nil => simp [TLCA12.MinBound.applyArgs]
  | cons x xs ih =>
    change f.nodes + 2 * (xs.length + 1) ≤
      (List.foldl Tm.ap (Tm.ap f x) xs).nodes
    have hx : 0 < x.nodes := nodes_pos x
    have hfx : f.nodes + 2 ≤ (Tm.ap f x).nodes := by
      change f.nodes + 2 ≤ f.nodes + x.nodes + 1
      omega
    have h := ih (f := Tm.ap f x)
    change (Tm.ap f x).nodes + 2 * xs.length ≤
      (List.foldl Tm.ap (Tm.ap f x) xs).nodes at h
    omega

private theorem repeat_lam_nodes (m : Nat) (t : Tm) :
    m + t.nodes = (Nat.repeat Tm.lam m t).nodes := by
  induction m with
  | zero => simp [Nat.repeat]
  | succ m ih =>
    simp only [Nat.repeat, Tm.nodes]
    rw [← ih]
    omega

/- A head spine with m inner binders and k arguments has at least 2+m+2k
nodes.  Every application contributes its argument and its application node.
-/
theorem spine_nodes_ge (m : Nat) (xs : List Tm) :
    2 + m + 2 * xs.length ≤ (TLCA12.MinBound.spine m xs).nodes := by
  rw [TLCA12.MinBound.spine, Tm.nodes, ← repeat_lam_nodes]
  have h := applyArgs_nodes (Tm.var m) xs
  have hv : 1 ≤ (Tm.var m : Tm).nodes := by simp [Tm.nodes]
  omega

/- Every endomorphism-typable head spine pays at least three nodes for each
inner binder.  This uses only the syntactic spine invariant, with no
normality or argument hypotheses.
-/
theorem spine_endAt_nodes {m r : Nat} {xs : List Tm}
    (hi : EndAt r (TLCA12.MinBound.spine m xs)) :
    2 + 3*m ≤ (TLCA12.MinBound.spine m xs).nodes := by
  have hm : m ≤ xs.length := TLCA12.MinBound.spineBound hi
  have hn := spine_nodes_ge m xs
  omega

/- In particular, a two-binder spine with any finite endomorphism typing has
at least eight nodes.
-/
theorem two_binder_nodes {r : Nat} {xs : List Tm}
    (hi : EndAt r (TLCA12.MinBound.spine 2 xs)) :
    8 ≤ (TLCA12.MinBound.spine 2 xs).nodes := by
  exact spine_endAt_nodes hi

/- A one-binder neutral spine has an order-zero endomorphism whenever it has
any finite-order endomorphism.  This is the exact one-binder consequence
used by small-witness searches.
-/
theorem one_binder_order_zero {xs : List Tm}
    (args : ∀ u ∈ xs, u.Below 1 ∧ u.Normal ∧ ∀ b, u ≠ .lam b)
    {r : Nat} (h : EndAt r (TLCA12.MinBound.spine 1 xs)) :
    EndAt 0 (TLCA12.MinBound.spine 1 xs) := by
  have hm := (TLCA12.MinBound.spine_iff r args).mp h
  exact (TLCA12.MinBound.spine_iff 0 args).mpr (by omega)

private def bot : Con [] .star := .all .star (.var .top)

private theorem bot_fits : bot.Fits 0 := by
  simp [bot, Con.Fits, Kind.order]

private def A : Con [] .star := .arr bot bot

private theorem A_fits : A.Fits 0 := ⟨bot_fits, bot_fits⟩

/- The two smallest nontrivial two-binder applications have explicit
order-zero endomorphism typings.  They are useful controls for any finite
shape split.
-/
theorem z_f : EndAt 0 (.lam (.lam (.ap (.var 1) (.var 0)))) := by
  have body : Ranked 0 [bot, A] (.ap (.var 1) (.var 0)) bot :=
    .ap (.var rfl A_fits) (.var rfl bot_fits)
  have inner : Ranked 0 [A] (.lam (.ap (.var 1) (.var 0))) A :=
    .lam body bot_fits
  exact ⟨[], A, .lam inner A_fits⟩

private def B : Con [] .star :=
  .all .star (.arr (.var .top) (bot.ren KRen.wk))

private theorem B_fits : B.Fits 0 := by
  refine ⟨Nat.zero_le _, ⟨Nat.zero_le _, ?_⟩⟩
  exact bot_fits.ren KRen.wk

private def C : Con [] .star := .arr B bot

private theorem C_fits : C.Fits 0 := ⟨B_fits, bot_fits⟩

theorem f_z : EndAt 0 (.lam (.lam (.ap (.var 0) (.var 1)))) := by
  have hf : Ranked 0 [B, C] (.var 0) B := .var rfl B_fits
  have hz : Ranked 0 [B, C] (.var 1) C := .var rfl C_fits
  have body : Ranked 0 [B, C] (.ap (.var 0) (.var 1)) bot := by
    simpa [B, bot, C] using
      (.ap (.inst C hf C_fits) hz :
        Ranked 0 [B, C] (.ap (.var 0) (.var 1)) bot)
  have inner : Ranked 0 [C] (.lam (.ap (.var 0) (.var 1))) C :=
    .lam body B_fits
  exact ⟨[], C, .lam inner C_fits⟩

/- Self-application is also an order-zero endomorphism once the inner
parameter is generalized.  The type is `∀X.X→⊥`.
-/
theorem z_z : EndAt 0 (.lam (.lam (.ap (.var 1) (.var 1)))) := by
  let Aw : Con [.star] .star := B.ren KRen.wk
  let X : Con [.star] .star := .var .top
  have ha : Aw.Fits 0 := B_fits.ren KRen.wk
  have hz : Ranked 0 [X, Aw] (.var 1) Aw := .var rfl ha
  have hu : Ranked 0 [X, Aw] (.var 1) (.arr Aw (bot.ren KRen.wk)) :=
    .inst Aw hz ha
  have hb : Ranked 0 [X, Aw] (.ap (.var 1) (.var 1)) (bot.ren KRen.wk) :=
    .ap hu hz
  have inner : Ranked 0 [Aw] (.lam (.ap (.var 1) (.var 1)))
      (.arr X (bot.ren KRen.wk)) :=
    .lam hb (by simp [X, Con.Fits, Kind.order])
  have gen : Ranked 0 [B] (.lam (.ap (.var 1) (.var 1))) B := by
    simpa [B] using (.gen inner (by simp [Kind.order]) :
      Ranked 0 [B] (.lam (.ap (.var 1) (.var 1)))
        (.all .star (.arr (.var .top) (bot.ren KRen.wk))))
  exact ⟨[], B, .lam gen B_fits⟩

open TLCA12.MinBound (NoAt unused_endAt_zero)

private theorem closed_lam {t : Tm} (hc : t.Below 0) (hn : t.Normal) :
    ∃ b, t = .lam b := by
  induction t with
  | var i => simp [Tm.Below] at hc
  | lam b => exact ⟨b, rfl⟩
  | ap f x ihf ihx =>
    obtain ⟨b, eb⟩ := ihf hc.1 hn.1
    exact (hn.2.2 b eb).elim

private theorem nodes_one {t : Tm} (h : t.nodes = 1) :
    ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | lam b =>
    have hb := nodes_pos b
    simp [Tm.nodes] at h
    omega
  | ap f x =>
    have hf := nodes_pos f
    have hx := nodes_pos x
    simp [Tm.nodes] at h
    omega

/- Every closed normal term below six nodes that has an endomorphism typing
already has an order-zero endomorphism typing.  The proof is a complete
shape split, with no finite search or enumeration oracle.
-/
theorem low_lt_six {r : Nat} {t : Tm} (hc : t.Below 0) (hn : t.Normal)
    (hs : t.nodes < 6) (h : EndAt r t) : EndAt 0 t := by
  obtain ⟨b, rfl⟩ := closed_lam hc hn
  change b.Below 1 at hc
  change b.Normal at hn
  change b.nodes + 1 < 6 at hs
  cases b with
  | var i =>
    have hi : i = 0 := by simp [Tm.Below] at hc; omega
    subst i
    simpa [TLCA12.MinBound.spine, TLCA12.MinBound.applyArgs, Nat.repeat] using
      (TLCA12.MinBound.spine_iff (m := 0) (xs := []) 0 (by simp)).mpr (by omega)
  | ap f x =>
    apply TLCA12.MinBound.neutral_endAt_zero (m := .ap f x)
      (by simpa [Tm.Below] using hc) (by simpa [Tm.Normal] using hn)
      (by simp)
  | lam c =>
    by_cases hu : NoAt 0 (.lam c)
    · exact unused_endAt_zero (m := .lam c)
        (by simpa [Tm.Below] using hc) (by simpa [Tm.Normal] using hn) hu
    change c.Below 2 at hc
    change c.Normal at hn
    change c.nodes + 2 < 6 at hs
    cases c with
    | var i =>
      have hi : i = 1 := by simp [NoAt] at hu; simp [Tm.Below] at hc; omega
      subst i
      exact (TLCA12.MinBound.no_K r h).elim
    | lam d =>
      change d.Below 3 at hc
      change d.Normal at hn
      change d.nodes + 3 < 6 at hs
      cases d with
      | var i =>
        have hi : i = 2 := by simp [NoAt] at hu; simp [Tm.Below] at hc; omega
        subst i
        exact (TLCA12.MinBound.no_projection_3 r h).elim
      | lam e =>
        change e.Below 4 at hc
        change e.Normal at hn
        change e.nodes + 4 < 6 at hs
        have hepos := nodes_pos e
        have heone : e.nodes = 1 := by omega
        obtain ⟨i, rfl⟩ := nodes_one heone
        have hi : i = 3 := by simp [NoAt] at hu; simp [Tm.Below] at hc; omega
        subst i
        exact (TLCA12.MinBound.no_projection_4 r h).elim
      | ap f x =>
        have hf := nodes_pos f
        have hx := nodes_pos x
        simp [Tm.nodes] at hs
        omega
    | ap f x =>
      have hcf := hc.1
      have hcx := hc.2
      have hf := nodes_pos f
      have hx := nodes_pos x
      simp [Tm.nodes] at hs
      have hfone : f.nodes = 1 := by omega
      have hxone : x.nodes = 1 := by omega
      obtain ⟨i, rfl⟩ := nodes_one hfone
      obtain ⟨j, rfl⟩ := nodes_one hxone
      have hi : i ≤ 1 := by simp [Tm.Below] at hcf; omega
      have hj : j ≤ 1 := by simp [Tm.Below] at hcx; omega
      have hi2 : i = 0 ∨ i = 1 := by omega
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
      · simp [NoAt] at hu
      · exact f_z
      · exact z_f
      · exact z_z

end TLCA12.MinBoundCut
