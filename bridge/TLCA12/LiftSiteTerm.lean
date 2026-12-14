import TLCA12.LiftSiteFactor

/-! Keep the original term, its full slot list and a single declaration
per port. Each occurrence is instantiated before the term is typed. -/
namespace TLCA12.Offset.LiftSite.Copies
open FomegaCollapse Scheme Palette

variable {K L : List Kind} {i : Nat} {X C E : Type} {D : Alphabet X}
  (p : Copies i C K L) (cs : List C) (S : Action D i K)
  {u v : C → List X}

theorem supply (b : Bounded i K) (pre : ∀ c, ∃ q, Same D (v c) (u c ++ q))
    {A : Con K .star} (fit : A.Fits i) :
    Ranked (i+1) [(p.pack cs S u A).ren (outerRen L _)]
      (.var 0) (A.sub (p.mix cs S v)) := by
  obtain ⟨s,hs,h⟩ := p.factor cs S pre
  exact .conv (elimBind (A := A.sub (p.mix cs S u)) p.bigger
    (.var rfl ((p.fitPack cs S b u fit).ren _)) s hs)
    (h A) ((fit.mono (Nat.le_succ _)).sub (p.fitMix cs S b v))

theorem term (b : Bounded i K) {es : List E} {A : Con K .star} {m : Tm}
    {B T : E → Con K .star} {f : E → C → List X}
    (fit : ∀ e, (T e).Fits i)
    (used : ∀ e ∈ es, T e = B e ∧ ∀ c, ∃ q, Same D (v c) (f e c ++ q))
    (typed : Ranked i (es.map B) m A) :
    Ranked (i+1) (es.map fun e => p.pack cs S (f e) (T e)) m (p.pack cs S v A) := by
  apply introBind p.bigger
  have g := (typed.mono (Nat.le_succ _)).sub _ (p.fitMix cs S b v)
  rw [← Tm.sub_id m]
  apply g.cut
  intro k U look _
  rw [List.getElem?_map,List.getElem?_map] at look
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨same,pre⟩ := used e (List.mem_of_getElem? he)
  rw [← same]
  apply (p.supply cs S b pre (fit e)).rename (fun _ => k)
  intro j A hj
  cases j with
  | zero => simpa [he] using hj
  | succ j => simp at hj

end TLCA12.Offset.LiftSite.Copies
