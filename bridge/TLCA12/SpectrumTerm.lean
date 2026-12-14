import TLCA12.SpectrumFactor

/-! Keep the original term, its full slot list and a single declaration
per port. Each occurrence is instantiated before the term is typed. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Palette LiftSite

variable {K L : List Kind} {r : Nat} {X C E : Type} {D : Alphabet X}
  (p : Copies (r+1) C K L) (cs : List C) (S : Action D (r+1) K)
  {u v : C → List X}

theorem supply (pre : ∀ c, ∃ q, Same D (v c) (u c ++ q))
    {A : Con K .star} (fit : A.Fits (r+1)) :
    Ranked (r+1) [(pack p cs S u A).ren (outerRen L _)]
      (.var 0) (A.sub (mix p cs S v)) := by
  obtain ⟨s,hs,h⟩ := factor p cs S pre
  exact .conv (elimBind (A := A.sub (mix p cs S u)) p.bounded
    (.var rfl ((fitPack p cs S u fit).ren _)) s hs)
    (h A) (fit.sub (fitMix p cs S v))

theorem term {es : List E} {A : Con K .star} {m : Tm}
    {B T : E → Con K .star} {f : E → C → List X}
    (fit : ∀ e, (T e).Fits (r+1))
    (used : ∀ e ∈ es, T e = B e ∧ ∀ c, ∃ q, Same D (v c) (f e c ++ q))
    (typed : Ranked (r+1) (es.map B) m A) :
    Ranked (r+1) (es.map fun e => pack p cs S (f e) (T e)) m (pack p cs S v A) := by
  apply introBind p.bounded
  have g := typed.sub _ (fitMix p cs S v)
  rw [← Tm.sub_id m]
  apply g.cut
  intro k U look _
  rw [List.getElem?_map,List.getElem?_map] at look
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨same,pre⟩ := used e (List.mem_of_getElem? he)
  rw [← same]
  apply (supply p cs S pre (fit e)).rename (fun _ => k)
  intro j A hj
  cases j with
  | zero => simpa [he] using hj
  | succ j => simp at hj

end TLCA12.Offset.Spectrum
