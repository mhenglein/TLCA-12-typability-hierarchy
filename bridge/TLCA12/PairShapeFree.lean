import TLCA12.PairShapeExtract

/-! Two unrelated substitutions suffice at incompatible words, at
any order including zero. Only two requests have to be made even
when the sets of ports and vertices are infinite. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {V E X : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {p : V → Option Tm} {a b : List X} [DecidableEq X]

theorem unrestricted (same : Adapter.Uniform G a b) (inc : ¬ Compatible D a b)
    (h : AnyPair G p r) : At D r G p := by
  obtain ⟨K,s,t,A,B,g⟩ := h
  let δ : KSub K [] := fun ⦃j⦄ _ => Con.dummy [] j
  have fit : KSub.Fits r δ := fun ⦃_⦄ _ hx => Con.dummy_fits _ hx
  let f : Bool → KSub K [] := fun i ⦃_⦄ x => ((if i then t else s) x).sub δ
  have hf (i : Bool) : KSub.Fits r (f i) := by
    cases i with
    | false => exact g.first.comp fit
    | true => exact g.second.comp fit
  let ts := [(a,false),(b,true)]
  have ok : ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v → f c = f d := by
    intro u c left v d right cmp
    simp only [ts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at left right
    rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases right with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (inc cmp)
    · exact False.elim (inc (fun i j dep => (cmp i j dep).symm))
    · rfl
  obtain ⟨W,S,σ,hs,res⟩ := Spectrum.literal g.bounded hf ok
  have reads (u c) (mem : (u,c) ∈ ts) (T : Con K .star) :
      S.run u (T.sub σ) = (T.sub (f c)).ren (fromEmpty W) := by
    rw [← S.seq_eq,Con.sub_sub,Con.sub_ren]
    congr 1
    funext i x
    exact res _ _ mem x
  refine ⟨W,S,fun z => (A z).sub σ,fun e => (B e).sub σ,fun z => (g.out z).sub hs,
    fun e => (g.input e).sub hs,?_,?_⟩
  · intro z m eq
    simpa only [List.map_map,Function.comp_def] using (g.term z m eq).sub σ hs
  · intro e
    rw [same.give,same.take,reads a false (by simp [ts]),reads b true (by simp [ts])]
    have link := ((g.edge e).sub δ fit).ren (fromEmpty W)
    simp only [List.map_cons,List.map_nil,Con.sub_sub] at link
    exact link

end TLCA12.Offset.PairShape
