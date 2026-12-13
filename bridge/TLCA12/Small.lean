import TLCA12
import FomegaCollapse.Negative
import FomegaCollapse.PositiveNormal

/-!
This file records a shorter, still closed and normal, endomorphism family.
The construction is the small variant suggested by Xuyang Peng's pinned
`Positive`/`Negative` development.  The proof below does not claim that these
terms are globally minimal.
-/
namespace TLCA12.Small

open FomegaCollapse
open FomegaCollapse.Tm
open FomegaCollapse.Positive

def bottom (V : List Kind) : Con V .star :=
  .all .star (.var .top)

def tau (r : Nat) (V : List Kind) : Con V .star :=
  .all (κ (r+1)) (.arr (L (r+1) (.var .top)) (bottom _))

/-- The two-call base case omits the continuation used by the positive tail. -/
def small : Nat → Tm
  | 0 => .lam (.lam
      (.ap (.ap (.var 1) (seed 0))
        (.ap (.var 1) (Tm.square (.var 0)))))
  | r+1 => .lam (.lam
      (.ap (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
        (tail (r+1) (.var 0))))

@[simp] theorem bottom_ren {V W : List Kind} (ρ : KRen V W) :
    (bottom V).ren ρ = bottom W := by
  rfl

@[simp] theorem bottom_sub {V W : List Kind} (s : KSub V W) :
    (bottom V).sub s = bottom W := by
  rfl

@[simp] theorem tau_ren {V W : List Kind} (r : Nat) (ρ : KRen V W) :
    (tau r V).ren ρ = tau r W := by
  simp only [tau, Con.ren, Positive.L_ren, bottom_ren, KRen.lift]

@[simp] theorem tau_open {V : List Kind} (r : Nat)
    (h : Con V (κ (r+1))) :
    Con.openAt (.arr (L (r+1) (.var .top)) (bottom _)) h =
      .arr (L (r+1) h) (bottom V) := by
  unfold Con.openAt
  simp only [Con.sub, Positive.L_sub]
  rw [show KSub.first h KVar.top = h by rfl, bottom_sub]

private theorem bottom_fits (r : Nat) (V : List Kind) :
    (bottom V).Fits r := by
  simp [bottom, Con.Fits, Kind.order]

private theorem tau_fits (r l : Nat) (hr : r+1 ≤ l) (V : List Kind) :
    (tau r V).Fits l := by
  refine ⟨?_, ?_⟩
  · simpa [tau, κ_order] using hr
  · have hh :
        (Con.var (KVar.top : KVar (κ (r+1) :: V) (κ (r+1)))).Fits l := by
      simpa [Con.Fits, κ_order] using hr
    exact ⟨Positive.L_fits hr hh, bottom_fits l (κ (r+1) :: V)⟩

private theorem bottom_inst {r : Nat} {V : List Kind} {Γ : OCtx V}
    {t : Tm} (h : Ranked r Γ t (bottom V))
    (B : Con V .star) (hB : B.Fits r) :
    Ranked r Γ t B := by
  have h' := Ranked.inst B h hB
  change Ranked r Γ t B at h'
  exact h'

private theorem positive_zero : EndAt 1 (small 0) := by
  let V : List Kind := [κ 1]
  let h : Con V (κ 1) := .var .top
  let fTy : Con V .star := L 1 h
  let zTy : Con V .star := (tau 0 []).ren KRen.wk
  let Γ : OCtx V := [fTy, zTy]
  have hh : h.Fits 1 := by
    simp [h, Con.Fits, κ_order]
  have hzfit : zTy.Fits 1 := by
    simpa [zTy] using tau_fits 0 1 (by omega) V
  have hffit : fTy.Fits 1 := by
    dsimp [fTy]
    exact Positive.L_fits (by omega) hh
  have hz : Ranked 1 Γ (.var 1) zTy := .var rfl hzfit
  have hf : Ranked 1 Γ (.var 0) fTy := .var rfl hffit
  have hseed : Ranked 1 Γ (seed 0) (L 1 (initial 0 V)) :=
    Positive.seed_typed (r := 0) (l := 1) (by omega) Γ
  have hi : (initial 0 V).Fits 1 :=
    Positive.initial_fits (r := 0) (l := 1) (by omega) V
  have hzseed : Ranked 1 Γ (.ap (.var 1) (seed 0)) (bottom V) := by
    have hzV : Ranked 1 Γ (.var 1) (tau 0 V) := by
      simpa [zTy] using hz
    have hz'' := Ranked.inst (initial 0 V) hzV hi
    change Ranked 1 Γ (.var 1)
      (Con.openAt (.arr (L 1 (.var .top)) (bottom _)) (initial 0 V)) at hz''
    rw [tau_open] at hz''
    exact .ap hz'' hseed
  have hsq : Ranked 1 Γ (Tm.square (.var 0))
      (L 1 (Positive.square 0 h)) :=
    Positive.twice (r := 0) (l := 1) (h := h) (by omega) hh
      (Γ := Γ) (i := 0) rfl
  have hsqf : (Positive.square 0 h).Fits 1 :=
    Positive.square_fits (r := 0) (l := 1) (by omega) hh
  have hzsquare : Ranked 1 Γ (.ap (.var 1) (Tm.square (.var 0))) (bottom V) := by
    have hzV : Ranked 1 Γ (.var 1) (tau 0 V) := by
      simpa [zTy] using hz
    have hz''' := Ranked.inst (Positive.square 0 h) hzV hsqf
    change Ranked 1 Γ (.var 1)
      (Con.openAt (.arr (L 1 (.var .top)) (bottom _)) (Positive.square 0 h))
      at hz'''
    rw [tau_open] at hz'''
    exact .ap hz''' hsq
  let B : Con V .star := .arr (bottom V) (bottom V)
  have hB : B.Fits 1 := by
    exact ⟨bottom_fits 1 V, bottom_fits 1 V⟩
  have hfirst : Ranked 1 Γ (.ap (.var 1) (seed 0)) B :=
    bottom_inst hzseed B hB
  have hbody : Ranked 1 Γ
      (.ap (.ap (.var 1) (seed 0))
        (.ap (.var 1) (Tm.square (.var 0)))) (bottom V) :=
    .ap hfirst hzsquare
  have hlam : Ranked 1 [zTy]
      (.lam (.ap (.ap (.var 1) (seed 0))
        (.ap (.var 1) (Tm.square (.var 0)))))
      (.arr fTy (bottom V)) := .lam hbody hffit
  have hgen : Ranked 1 [tau 0 []]
      (.lam (.ap (.ap (.var 1) (seed 0))
        (.ap (.var 1) (Tm.square (.var 0))))) (tau 0 []) := by
    have h := Ranked.gen (Γ := [tau 0 []]) (i := κ 1) hlam (by simp [κ_order])
    simpa [tau, bottom, zTy] using h
  refine ⟨[], tau 0 [], ?_⟩
  exact .lam hgen (tau_fits 0 1 (by omega) [])

private theorem positive_succ (r : Nat) : EndAt (r+2) (small (r+1)) := by
  let l : Nat := r+2
  let V : List Kind := [κ l]
  let h : Con V (κ l) := .var .top
  let fTy : Con V .star := L l h
  let zTy : Con V .star := (tau (r+1) []).ren KRen.wk
  let Γ : OCtx V := [fTy, zTy]
  have hh : h.Fits l := by
    simp [h, l, Con.Fits, κ_order]
  have hzfit : zTy.Fits l := by
    simpa [zTy] using tau_fits (r+1) l (by dsimp [l]; omega) V
  have hffit : fTy.Fits l := by
    dsimp [fTy]
    exact Positive.L_fits (by dsimp [l]; omega) hh
  have hz : Ranked l Γ (.var 1) zTy := .var rfl hzfit
  have hf : Ranked l Γ (.var 0) fTy := .var rfl hffit
  have hseed : Ranked l Γ (seed (r+1))
      (L l (initial (r+1) V)) :=
    Positive.seed_typed (r := r+1) (l := l) (by dsimp [l]; omega) Γ
  have hi : (initial (r+1) V).Fits l :=
    Positive.initial_fits (r := r+1) (l := l) (by dsimp [l]; omega) V
  have hzseed : Ranked l Γ (.ap (.var 1) (seed (r+1))) (bottom V) := by
    have hzV : Ranked l Γ (.var 1) (tau (r+1) V) := by
      simpa [zTy] using hz
    have hz' := Ranked.inst (initial (r+1) V) hzV hi
    change Ranked l Γ (.var 1)
      (Con.openAt (.arr (L l (.var .top)) (bottom _))
        (initial (r+1) V)) at hz'
    rw [tau_open] at hz'
    exact .ap hz' hseed
  have hsq : Ranked l Γ (Tm.square (.var 0))
      (L l (Positive.square (r+1) h)) :=
    Positive.twice (r := r+1) (l := l) (h := h)
      (by dsimp [l]; omega) hh (Γ := Γ) (i := 0) rfl
  have hsqf : (Positive.square (r+1) h).Fits l :=
    Positive.square_fits (r := r+1) (l := l) (by dsimp [l]; omega) hh
  have hzsquare : Ranked l Γ
      (.ap (.var 1) (Tm.square (.var 0))) (bottom V) := by
    have hzV : Ranked l Γ (.var 1) (tau (r+1) V) := by
      simpa [zTy] using hz
    have hz' := Ranked.inst (Positive.square (r+1) h) hzV hsqf
    change Ranked l Γ (.var 1)
      (Con.openAt (.arr (L l (.var .top)) (bottom _))
        (Positive.square (r+1) h)) at hz'
    rw [tau_open] at hz'
    exact .ap hz' hsq
  obtain ⟨B, htail, hBfit⟩ :=
    Positive.tail_typed (r := r+1) (l := l)
      (by dsimp [l]; omega) (h := h) hh hf
  let C : Con V .star := .arr (bottom V) (.arr B (bottom V))
  have hCfit : C.Fits l := by
    exact ⟨bottom_fits l V, ⟨hBfit, bottom_fits l V⟩⟩
  have hfirst : Ranked l Γ (.ap (.var 1) (seed (r+1))) C :=
    bottom_inst hzseed C hCfit
  have hmid : Ranked l Γ
      (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
      (.arr B (bottom V)) := .ap hfirst hzsquare
  have hbody : Ranked l Γ
      (.ap (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
        (tail (r+1) (.var 0))) (bottom V) := .ap hmid htail
  have hlam : Ranked l [zTy]
      (.lam (.ap (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
        (tail (r+1) (.var 0))))
      (.arr fTy (bottom V)) := .lam hbody hffit
  have hgen : Ranked l [tau (r+1) []]
      (.lam (.ap (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
        (tail (r+1) (.var 0)))) (tau (r+1) []) := by
    have h := Ranked.gen (Γ := [tau (r+1) []]) (i := κ l) hlam
      (by dsimp [l]; simp [κ_order])
    simpa [tau, bottom, zTy, l] using h
  refine ⟨[], tau (r+1) [], ?_⟩
  exact .lam hgen (tau_fits (r+1) l (by dsimp [l]; omega) [])

private def keepFirst : Nat → Nat
  | 0 => 0
  | i+1 => i+2

private theorem dropSecond {r : Nat} {W : List Kind} {P R : Con W .star}
    {t : Tm} {A : Con W .star} (h : Ranked r [P, R] t A)
    (e : t.ren keepFirst = t) : Ranked r [P] t A := by
  have h' : Ranked r [P, R] (t.ren keepFirst) A := by
    simpa [e] using h
  apply Ranked.unrename keepFirst h'
  intro i T hi
  cases i with
  | zero => exact hi
  | succ i => simp [keepFirst] at hi

private theorem keepFirst_square :
    (Tm.square (.var 0)).ren keepFirst = Tm.square (.var 0) := by
  simp [Tm.square, Tm.ren, Tm.up, keepFirst]

private theorem keepFirst_tail (r : Nat) :
    (tail r (.var 0)).ren keepFirst = tail r (.var 0) := by
  rw [Tm.tail_ren]
  rfl

private theorem negative_zero : ¬ EndAt 0 (small 0) := by
  rintro ⟨V, A, h⟩
  change Ranked 0 []
      (.lam (.lam
        (.ap (.ap (.var 1) (seed 0))
          (.ap (.var 1) (Tm.square (.var 0)))))) (.arr A A) at h
  obtain ⟨W, ρ, P, Q, hP, hd, hb⟩ := h.inv_lam.body.opening
  obtain ⟨C, _, h₁, hmove⟩ := hb.inv_ap
  have d := hd.ren ρ
  obtain ⟨z, hz, h₀⟩ := h₁.arg (i := 1) (by simp) d hP
  obtain ⟨s, hs, h₁⟩ := hmove.arg (i := 1) (by simp) d hP
  apply Negative.Calls.impossible
    (⟨P, P, s, z, hs, hz, ?_, ?_, ?_⟩ : Negative.Calls 0 W)
  · apply Ranked.unrename (fun i => i+2) (Γ := [P, A.ren ρ])
    · rw [seed_ren]
      exact h₀
    · intro i T hi
      simp at hi
  · exact dropSecond h₁ keepFirst_square
  · change Ranked 0 [P] (tail 0 (.var 0)) P
    simpa [tail] using (Ranked.var (Γ := [P]) (i := 0) (a := P) rfl hP)

private theorem negative_succ (r : Nat) :
    ¬ EndAt (r+1) (small (r+1)) := by
  rintro ⟨V, A, h⟩
  change Ranked (r+1) []
      (.lam (.lam
        (.ap (.ap (.ap (.var 1) (seed (r+1)))
          (.ap (.var 1) (Tm.square (.var 0))))
          (tail (r+1) (.var 0))))) (.arr A A) at h
  obtain ⟨W, ρ, P, Q, hP, hd, hb⟩ := h.inv_lam.body.opening
  obtain ⟨C, _, h₂, hfinish⟩ := hb.inv_ap
  obtain ⟨_, _, h₁, hmove⟩ := h₂.inv_ap
  have d := hd.ren ρ
  obtain ⟨z, hz, h₀⟩ := h₁.arg (i := 1) (by simp) d hP
  obtain ⟨s, hs, h₁⟩ := hmove.arg (i := 1) (by simp) d hP
  apply Negative.Calls.impossible
    (⟨P, C, s, z, hs, hz, ?_, ?_, ?_⟩ : Negative.Calls (r+1) W)
  · apply Ranked.unrename (fun i => i+2) (Γ := [P, A.ren ρ])
    · rw [seed_ren]
      exact h₀
    · intro i T hi
      simp at hi
  · exact dropSecond h₁ keepFirst_square
  · exact dropSecond hfinish (keepFirst_tail (r+1))

theorem positive (r : Nat) : EndAt (r+1) (small r) := by
  cases r with
  | zero => exact positive_zero
  | succ r => exact positive_succ r

theorem negative (r : Nat) : ¬ EndAt r (small r) := by
  cases r with
  | zero => exact negative_zero
  | succ r => exact negative_succ r

theorem exact_order (r i : Nat) : EndAt i (small r) ↔ r < i := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => negative r (h.mono e))
  · intro e
    exact (positive r).mono e

theorem endomorphism_omega (r : Nat) :
    ∃ (V : List Kind) (A : Con V .star),
      Omega [] (small r) (.arr A A) :=
  (positive r).omega

private theorem tail_nodes_succ (r : Nat) (f : Tm) :
    (tail (r+1) f).nodes = f.nodes + 8*r + 4 := by
  induction r generalizing f with
  | zero => simp [tail, nodes, seed, K]
  | succ r ih =>
    rw [tail, ih]
    simp [nodes, seed, D]
    omega

private theorem ren_nodes (f : Tm) (ρ : Nat → Nat) :
    (f.ren ρ).nodes = f.nodes := by
  induction f generalizing ρ with
  | var => rfl
  | ap f x ihf ihx => simp [Tm.ren, nodes, ihf, ihx]
  | lam f ih => simp [Tm.ren, nodes, ih]

private theorem square_nodes (f : Tm) :
    (Tm.square f).nodes = 2*f.nodes + 4 := by
  simp [Tm.square, nodes, ren_nodes]
  omega

theorem nodes_zero : (small 0).nodes = 16 := by
  rfl

theorem nodes_succ (r : Nat) : (small (r+1)).nodes = 8*(r+1) + 18 := by
  simp [small, nodes, seed, D, square_nodes, tail_nodes_succ]
  omega

theorem node_count (r : Nat) :
    (small r).nodes = match r with
      | 0 => 16
      | j+1 => 8*(j+1) + 18 := by
  cases r with
  | zero => exact nodes_zero
  | succ r => exact nodes_succ r

theorem closed (r : Nat) : (small r).Below 0 := by
  cases r with
  | zero =>
    simp [small, Below, Tm.square, Tm.ren, seed, K]
  | succ r =>
    have hf : Below 2 (.var 0) := by simp [Below]
    have ht := tail_below (n := 2) hf (r+1)
    have hs : Below 2 (seed (r+1)) := by
      simp [seed, D, Below]
    have hq : Below 2 (Tm.square (.var 0)) := by
      simp [Tm.square, Below, Tm.ren]
    simp [small, Below, ht, hs, hq]

theorem normal (r : Nat) : (small r).Normal := by
  cases r with
  | zero =>
    simp [small, Normal, Tm.square, Tm.ren, seed, K]
  | succ r =>
    have hf : Normal (.var 0) := trivial
    have ht := tail_normal (f := (.var 0)) hf (by simp) (r+1)
    have hs : Normal (seed (r+1)) := by
      simp [seed, D, Normal]
    have hq : Normal (Tm.square (.var 0)) := by
      simp [Tm.square, Normal, Tm.ren]
    simp [small, Normal, ht, hs, hq]

theorem omega_typable (r : Nat) : OmegaTypable (small r) := by
  obtain ⟨A, hA⟩ := normal_typable (closed r) (normal r)
  exact ⟨[], [], A, hA.omega⟩

end TLCA12.Small
