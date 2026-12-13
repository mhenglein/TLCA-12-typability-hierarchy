import TLCA12.OffsetPlan
import TLCA12.OffsetClose

/-! Every aligned witness gives ordinary shared declarations, including
on cyclic diagrams. The choice of a continuation uses only the words. -/
namespace TLCA12.Offset
open FomegaCollapse Scheme Network

variable {V E X : Type} {r : Nat} {K W : List Kind} {D : Alphabet X}
  {G : Diagram V E X} {p : V → Option Tm} {S : Action D r K}
  {A : V → Con K .star} {B : E → Con K .star} {s : V → List X}

private theorem port (h : Realizes G p S A B) {v : V} (hs : Aligned D G s v)
    (e : E) (he : e ∈ G.slots v) :
    ∃ z, Ranked r [(S.run (s (G.src e)) (A (G.src e))).sub (S.seq z)] (.var 0)
      (S.run (s v) (B e)) := by
  obtain ⟨w,z,f,g⟩ := hs e he
  have link := act (h.edge e) S w
  rw [← S.apply_append,← S.apply_append] at link
  refine ⟨z,?_⟩
  rw [S.seq_eq,← S.apply_append]
  apply changeInput _ (link.conv (S.congr f _).symm (S.fit _ (h.input _)))
  exact .conv (.var rfl (S.fit _ (h.out _))) (S.congr g _).symm (S.fit _ (h.out _))

private theorem useClosed {T U : Con K .star} {δ : KSub K W} {ρ : KRen W K}
    {σ : KSub K K} (ok : Bounded r W) (f : KSub.Fits r δ) (g : KSub.Fits r σ)
    (hT : T.Fits r) (back : (T.sub δ).ren ρ = T)
    (use : Ranked r [T.sub σ] (.var 0) U) :
    Ranked r [(Scheme.close (T.sub δ)).ren (fromEmpty W)] (.var 0) (U.sub δ) := by
  let s : KSub W W := fun ⦃_⦄ x => (σ (ρ x)).sub δ
  have fit : KSub.Fits r s := fun ⦃_⦄ x hx => (g _ hx).sub f
  have same : (T.sub δ).sub s = (T.sub σ).sub δ := by
    let τ : KSub K W := fun ⦃_⦄ x => (σ x).sub δ
    rw [Con.sub_sub T σ δ]
    exact (Con.ren_sub (T.sub δ) ρ τ).symm.trans (congrArg (Con.sub τ) back)
  have arg := use.sub δ f
  rw [List.map_cons,List.map_nil,← same] at arg
  apply changeInput _ arg
  have closed := close_fits ok (hT.sub f)
  exact eliminate ok (.var rfl (closed.ren (fromEmpty W))) s fit

/-- Order-preserving elimination of the edge conditions. All resulting
types are closed, and the raw programs and their slot order are unchanged. -/
theorem lower (hs : Schedulable D G) (h : At D r G p) :
    ∃ T : V → Con [] .star, ∀ v, Node r G.d p T v := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨K,S,A,B,h⟩ := h
  obtain ⟨W,δ,ρ,ok,f,back⟩ := restrict r K
  let T (u : V) := S.run (s u) (A u)
  let L (u : V) := Scheme.close ((T u).sub δ)
  have fit (u : V) : (T u).Fits r := S.fit _ (h.out u)
  refine ⟨L,fun v => ⟨close_fits ok ((fit v).sub f),?_⟩⟩
  intro t ht
  apply bindAll ok
  have client := ((h.term v _ ht).sub _ (S.bound (s v))).sub _ f
  simp only [List.map_map,Function.comp_def,Action.seq_eq] at client
  rw [← Tm.sub_id t]
  apply client.cut
  intro i C get _
  rw [List.getElem?_map] at get
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨z,use⟩ := port h (hs v) e (List.mem_of_getElem? he)
  have term := useClosed ok f (S.bound z) (fit _) (back _ (fit _)) use
  apply term.rename (fun _ => i)
  intro j Y hy
  cases j with
  | zero =>
    simpa [Diagram.d,he,L,T] using hy
  | succ j => simp at hy

theorem iff_order (hs : Schedulable D G) :
    At D r G p ↔ AtOrder r G.d p :=
  ⟨fun h => ⟨[],lower hs h⟩,free D⟩

theorem acyclic_iff (fin : FiniteGraph V) (acyclic : Acyclic G.d) (joint : Joint D G) :
    At D r G p ↔ AtOrder r G.d p :=
  iff_order (possible fin acyclic joint)

end TLCA12.Offset
