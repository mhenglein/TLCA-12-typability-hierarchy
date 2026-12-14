import TLCA12.LiftSiteLocal

/-! Arbitrary kinds and repeated outputs. The demand list need not
have distinct words, and it can mention a label at many words. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Palette Mismatch

variable {C X : Type} {D : Alphabet X} {r : Nat} {j : Kind} [DecidableEq X]
  {ts : List (List X × C)} {f : C → Con [] j}

theorem machine (fit : ∀ c, (f c).Fits r)
    (ok : ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v → f c = f d) :
    ∃ M : MachineAt D r j, ∀ u c, (u,c) ∈ ts → M.read u = some (f c) := by
  classical
  induction ts with
  | nil => exact ⟨voidMachineAt D r j,by simp⟩
  | cons hd ts ih =>
    let a := f hd.2
    let ys := ((hd :: ts).filter fun z => f z.2 = a).map Prod.fst
    let ns := ((hd :: ts).filter fun z => f z.2 ≠ a).map Prod.fst
    have clash : ∀ u ∈ ys, ∀ v ∈ ns, ¬ Compatible D v u := by
      intro u hu v hv e
      obtain ⟨⟨_,c⟩,p,rfl⟩ := List.mem_map.mp hu
      obtain ⟨⟨_,d⟩,q,rfl⟩ := List.mem_map.mp hv
      simp only [List.mem_filter,decide_eq_true_eq] at p q
      exact q.2 ((ok _ d q.1 _ c p.1 e).trans p.2)
    obtain ⟨M,yes,no⟩ := cuts ys ns clash
    obtain ⟨F,h⟩ := ih (fun u c hu v d hv =>
      ok u c (List.mem_cons_of_mem _ hu) v d (List.mem_cons_of_mem _ hv))
    refine ⟨attachAt M F a (fit _),?_⟩
    intro u c hu
    by_cases e : f c = a
    · rw [e]
      exact pickedAt M F a (fit _) (yes u
        (List.mem_map.mpr ⟨(u,c),List.mem_filter.mpr ⟨hu,decide_eq_true e⟩,rfl⟩))
    · rw [skippedAt M F a (fit _) (no u
        (List.mem_map.mpr ⟨(u,c),List.mem_filter.mpr ⟨hu,decide_eq_true e⟩,rfl⟩))]
      rcases List.mem_cons.mp hu with eq | mem
      · subst hd; exact (e rfl).elim
      · exact h u c mem

theorem single (hj : j.order ≤ r) (fit : ∀ c, (f c).Fits r)
    (ok : ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v → f c = f d) :
    ∃ (V : List Kind) (S : Action D r V) (U : Con V j), U.Fits r ∧
      ∀ u c, (u,c) ∈ ts → U.sub (S.seq u) = (f c).ren (fromEmpty V) := by
  obtain ⟨M,h⟩ := machine fit ok
  obtain ⟨V,S,U,b,read⟩ := M.realize hj
  refine ⟨V,S,U,b,?_⟩
  intro u c hu
  rw [← runAt_seq]
  exact read u (f c) (h u c hu)

end TLCA12.Offset.Spectrum
