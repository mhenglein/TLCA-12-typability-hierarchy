import TLCA12.PairShapeProbePaint

/-! Check all used links by literal equality. An entire class of
ports can share one parameter if their receiving words are equal. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

private theorem packSub (ps : OCtx K) (s : KSub K K) :
    (packTy ps).sub s = packTy (ps.map (Con.sub s)) := by
  induction ps with
  | nil => rfl
  | cons P ps ih => simp only [packTy,pairTy,Con.sub,List.map_cons,Con.sub_wk,ih,KSub.lift]

private theorem constant (es : List E) (P : E → Con K .star) (s : KSub K K)
    (h : ∀ e ∈ es, (P e).sub s = Fan.name K) :
    (es.map P).map (Con.sub s) = pool K es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,h e List.mem_cons_self,ih (fun f hf => h f (List.mem_cons_of_mem _ hf))]
    rfl

variable [DecidableEq X] {S : Action D 0 K} {P : E → Con K .star}

theorem wire (blocked : Blocked D G) (ok : ∀ e, Signal S (G.take e) (P e))
    (f : E) (used : Cyclic.Used G f) :
    S.run (G.take f) (input G P f) = S.run (G.give f) (output G P (G.src f)) := by
  obtain ⟨v,hf⟩ := used
  have tags (e) (he : e ∈ G.slots (G.src f)) : (P e).sub (S.seq (G.give f)) = Fan.name K :=
    (ok e).2.2 _ (fun h => blocked v f hf e he (fun a b dep => (h a b dep).symm))
  rw [← S.seq_eq,← S.seq_eq,input,output,Cyclic.prodSub,Cyclic.prodSub,packSub,packSub,
    (ok f).2.1,constant _ _ _ tags,pool,List.map_replicate]
  rfl

def FiniteInputs (G : Diagram V E X) := ∃ ws : List (List X), ∀ e, G.take e ∈ ws

omit [DecidableEq X] in
theorem listed (G : Diagram V E X) (ports : Network.FiniteGraph E) : FiniteInputs G := by
  obtain ⟨es,_,all⟩ := ports
  exact ⟨es.map G.take,fun e => List.mem_map.mpr ⟨e,all e,rfl⟩⟩

end TLCA12.Offset.PairShape.Probe
