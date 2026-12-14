import TLCA12.SpectrumTerm

/-! Selecting at the supplying and receiving colors yields closed
instances. The earlier lemma on closed instances applies at exactly
the order of the source. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite

variable {K L : List Kind} {r : Nat} {X C : Type} {D : Alphabet X}
  (p : Copies (r+1) C K L) (cs : List C) (S : Action D (r+1) K)
  {u v : C → List X} {A B : Con K .star}

theorem edge [DecidableEq C] {c d : C} (hc : c ∈ cs) (hd : d ∈ cs)
    (ha : A.Fits (r+1)) (hb : B.Fits (r+1)) {z : List X}
    (h : Ranked (r+1) [(S.run (u c) A).sub (S.seq z)] (.var 0) (S.run (v d) B)) :
    Ranked (r+1) [(Spectrum.action r cs K).run [c] (pack p cs S u A)] (.var 0)
      ((Spectrum.action r cs K).run [d] (pack p cs S v B)) := by
  have g := (p.closed c d (S.bound z) (S.fit _ ha) h).ren (fromEmpty (names r cs K))
  have left := (Spectrum.action r cs K).fit [c] (fitPack p cs S u ha)
  have right := (Spectrum.action r cs K).fit [d] (fitPack p cs S v hb)
  have middle := close_fits p.bounded ((S.fit (u c) ha).ren (p.put c))
  apply changeInput _ (.conv g (pick p cs S hd v hb).symm right)
  exact .conv (.var rfl left) (pick p cs S hc u ha) (middle.ren _)

end TLCA12.Offset.Spectrum
