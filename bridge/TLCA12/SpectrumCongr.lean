import TLCA12.SpectrumPack

/-! Even in the pointwise case the selector itself preserves actual
conversion of arguments. This is needed before selection, with the
selector variable still free. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse LiftSite

variable {W : List Kind} {C : Type} {r : Nat} {j k : Kind} {cs : List C}

private theorem feed (q : Con W (Choice.arity j cs)) (f g : C → Con W j)
    (h : ∀ c, (f c).Conv (g c)) :
    (Choice.feed cs q f).Conv (Choice.feed cs q g) := by
  suffices ∀ s, q.Conv s → (Choice.feed cs q f).Conv (Choice.feed cs s g) from
    this q (.refl _)
  induction cs with
  | nil => exact fun _ e => e
  | cons c cs ih => exact fun s e => ih (q.ap (f c)) (s.ap (g c)) (.ap e (h c))

theorem Stop.congr (p : Stop r j k) (q : Con W (Choice.arity k cs)) (f g : C → Con W j)
    (h : ∀ c, (f c).Conv (g c)) :
    (Stop.blend cs p q f).Conv (Stop.blend cs p q g) := by
  induction p generalizing W with
  | done => exact feed q f g h
  | step _ _ ih =>
    exact .lam (ih (q.ren KRen.wk)
      (fun c => ((f c).ren KRen.wk).ap (.var .top))
      (fun c => ((g c).ren KRen.wk).ap (.var .top))
      (fun c => .ap ((h c).ren KRen.wk) (.refl _)))

end TLCA12.Offset.Spectrum
