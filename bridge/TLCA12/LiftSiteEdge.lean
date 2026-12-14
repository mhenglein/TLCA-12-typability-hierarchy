import TLCA12.LiftSitePack

/-! At an edge, the two selected blocks can be different. Use the
extra suffix on the supplying side and then close the receiving side. -/
namespace TLCA12.Offset.LiftSite.Copies
open FomegaCollapse Scheme

variable {K L : List Kind} {i : Nat} {X C : Type} {D : Alphabet X}
  (p : Copies i C K L) (cs : List C) (S : Action D i K)
  {u v : C → List X} {A B : Con K .star}

theorem closed (c d : C) {σ : KSub K K} (fit : KSub.Fits i σ)
    (hA : A.Fits i) (h : Ranked i [A.sub σ] (.var 0) B) :
    Ranked i [close (A.ren (p.put c))] (.var 0) (close (B.ren (p.put d))) := by
  let f : KSub K L := fun ⦃_⦄ x => (σ x).ren (p.put d)
  obtain ⟨s,hs,e⟩ := p.split (fun _ => f) (fun _ ⦃_⦄ x hx => (fit x hx).ren _)
  have same : (A.ren (p.put c)).sub s = (A.sub σ).ren (p.put d) := by
    rw [Con.ren_sub,Con.sub_ren]
    congr 1
    funext j x
    exact e c x
  apply introduce p.bounded
  apply changeInput _ (h.ren (p.put d))
  rw [← same]
  exact eliminate p.bounded (.var rfl ((close_fits p.bounded (hA.ren _)).ren _)) s hs

theorem edge [DecidableEq C] (b : Bounded i K) {c d : C} (hc : c ∈ cs) (hd : d ∈ cs)
    (ha : A.Fits i) (hb : B.Fits i) {z : List X}
    (h : Ranked i [(S.run (u c) A).sub (S.seq z)] (.var 0) (S.run (v d) B)) :
    Ranked (i+1) [(action cs b).run [c] (p.pack cs S u A)] (.var 0)
      ((action cs b).run [d] (p.pack cs S v B)) := by
  have g := ((p.closed c d (S.bound z) (S.fit _ ha) h).mono (Nat.le_succ _)).ren
    (fromEmpty (selectors cs K))
  have left := (action cs b).fit [c] (p.fitPack cs S b u ha)
  have right := (action cs b).fit [d] (p.fitPack cs S b v hb)
  have middle := (close_fits p.bounded ((S.fit (u c) ha).ren (p.put c))).mono (Nat.le_succ _)
  apply changeInput _ (.conv g (p.pick cs S b hd v B).symm right)
  exact .conv (.var rfl left) (p.pick cs S b hc u A) (middle.ren _)

end TLCA12.Offset.LiftSite.Copies
