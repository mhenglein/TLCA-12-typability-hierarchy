import TLCA12.LongPathTerm

/-! One common type for all vertices, using Peng's positive typing
of the seed, squaring step and final observation. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse FomegaCollapse.Positive Network

variable {K : List Kind} {j r n : Nat} {Γ : OCtx K}

private theorem joinThree {a b c : Tm} {A B D : Con K .star}
    (hk : Ranked r Γ (.var 0) (C K))
    (ha : Ranked r Γ a A) (hb : Ranked r Γ b B) (hc : Ranked r Γ c D) :
    Ranked r Γ (triple a b c) (J K) := by
  have f := Ranked.inst A hk ha.fits
  have g := Ranked.inst B f hb.fits
  have h := Ranked.inst D g hc.fits
  have drop (X Y : Con K .star) : (X.ren KRen.wk).sub (KSub.first Y) = X :=
    Con.open_wk X Y
  simp only [Con.openAt, Con.sub, KSub.first, KSub.lift, Con.sub_wk, drop] at h
  exact .ap (.ap (.ap h ha) hb) hc

private theorem call {x y : Tm} {p : Con K (κ (j+1))}
    (hx : Ranked r Γ x (sigma j K)) (hp : p.Fits r)
    (hy : Ranked r Γ y (L (j+1) p)) :
    Ranked r Γ (.ap x y) (.arr (C K) (J K)) := by
  have f := Ranked.inst p hx hp
  rw [sigma_open] at f
  exact .ap f hy

private theorem allCalls (hj : j+1 ≤ r) {p : Con K (κ (j+1))}
    (hp : p.Fits r) (f : Γ[1]? = some (L (j+1) p))
    (g : Ranked r Γ (.var 0) (C K))
    (xs : ∀ k, k < n → Γ[k+2]? = some (sigma j K)) :
    ∃ U, Ranked r Γ (calls j n) U := by
  induction n with
  | zero => exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨T,h⟩ := ih (fun k hk => xs k (by omega))
    have a := Ranked.var (xs n (Nat.lt_succ_self n)) (sigma_fits hj _)
    exact ⟨_,joinThree g (call a (initial_fits hj K) (seed_typed hj Γ))
      (call a (square_fits hj hp) (twice hj hp f)) h⟩

theorem upper {V : Type} (d : V → List V) (j : Nat) :
    AtOrder (j+1) d (fun v => some (labels d j v)) := by
  refine ⟨[],fun _ => sigma j [],fun v => ⟨sigma_fits (Nat.le_refl _) _,?_⟩⟩
  rintro t ht
  cases ht
  let K := [κ (j+1)]
  let p : Con K (κ (j+1)) := .var .top
  have hp : p.Fits (j+1) := by simp [p,Con.Fits]
  have hj := Nat.le_refl (j+1)
  let Δ := C K :: L (j+1) p :: (d v).map (fun _ => sigma j K)
  have g : Ranked (j+1) Δ (.var 0) (C K) := .var rfl (C_fits _)
  have f : Ranked (j+1) Δ (.var 1) (L (j+1) p) := .var rfl (L_fits hj hp)
  obtain ⟨U,h⟩ := allCalls (n := (d v).length) hj hp (Γ := Δ) rfl g (by
    intro k hk
    simp [Δ, List.getElem?_map, List.getElem?_eq_getElem hk])
  obtain ⟨B,b,_⟩ := tail_typed hj hp f
  refine Ranked.gen ?_ (by simp)
  refine Ranked.lam (Ranked.lam ?_ (C_fits _)) (L_fits hj hp)
  simp only [OCtx.wk,List.map_map,Function.comp_def,sigma_ren]
  exact joinThree g h g b

end TLCA12.Offset.LongPath
