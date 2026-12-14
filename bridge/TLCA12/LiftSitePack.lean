import TLCA12.LiftSiteAction
import TLCA12.LiftSiteBind

/-! A single type represents a family indexed by colors. Selection
recovers the closed instance with the parameters for that color.
All other parameter blocks remain bound but unused. -/
namespace TLCA12.Offset.LiftSite.Copies
open FomegaCollapse Scheme Palette

variable {K L : List Kind} {i : Nat} {X C : Type} {D : Alphabet X}
  (p : Copies i C K L) (cs : List C) (S : Action D i K)

def mix (u : C → List X) : KSub K (L ++ selectors cs K) :=
  fun ⦃_⦄ x =>
    Choice.feed cs ((Con.var (name cs x)).ren (outerRen L _))
      (fun c => ((S.seq (u c) x).ren (p.put c)).ren (localRen L _))

def pack (u : C → List X) (A : Con K .star) : Con (selectors cs K) .star :=
  bind _ L (A.sub (p.mix cs S u))

theorem fitMix (b : Bounded i K) (u : C → List X) :
    KSub.Fits (i+1) (p.mix cs S u) := by
  intro j x _
  apply Choice.feedFits
  · exact Nat.le_trans (Choice.low j cs) (Nat.succ_le_succ (bound b x))
  · intro c
    exact (((S.bound (u c) x (bound b x)).ren _).ren _).mono (Nat.le_succ _)

theorem bigger (p : Copies i C K L) : Bounded (i+1) L :=
  fun j hj => Nat.le.step (p.bounded j hj)

theorem fitPack (b : Bounded i K) (u : C → List X) {A : Con K .star} (h : A.Fits i) :
    (p.pack cs S u A).Fits (i+1) :=
  bindFits p.bigger ((h.mono (Nat.le_succ _)).sub (p.fitMix cs S b u))

variable [DecidableEq C]

theorem pick (b : Bounded i K) {c : C} (hc : c ∈ cs) (u : C → List X) (A : Con K .star) :
    ((action cs b).run [c] (p.pack cs S u A)).Conv
      ((close ((S.run (u c) A).ren (p.put c))).ren (fromEmpty _)) := by
  unfold pack
  simp only [Action.run]
  apply specialize
  rw [← S.seq_eq, Con.sub_sub, Con.sub_ren, Con.sub_ren]
  apply Con.sub_congr
  intro j x
  simp only [mix,Choice.feedSub,outerSub,localSub,Con.sub,action,readRow]
  exact Choice.select hc (fun d => ((S.seq (u d) x).ren (p.put d)).ren (localRen L _))
    _ (outerRen L _)

end TLCA12.Offset.LiftSite.Copies
