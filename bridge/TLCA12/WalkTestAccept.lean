import TLCA12.WalkTestTyping

/-! The same action aligns every coordinate, including at unused ports. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable [DecidableEq E] {ps ms : List (List E)}
  {S : Action D 0 K} {P : List E → Con K .star}

omit [DecidableEq E] in
theorem agree {A B : List E → Con K .star} (h : ∀ p ∈ ps, A p = B p) :
    rowTy A ps = rowTy B ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [rowTy,rowTy,h p List.mem_cons_self,
      ih (fun q m => h q (List.mem_cons_of_mem _ m))]

theorem wire (g : Table G ps S P) (e : E) :
    S.run (G.take e) (bundle ps (inp G P e)) =
      S.run (G.give e) (bundle ps (out G P (G.src e))) := by
  rw [← S.seq_eq,← S.seq_eq,bundle,bundle,Cyclic.prodSub,Cyclic.prodSub,rowSub,rowSub]
  apply congrArg (Cyclic.tripleTy (Fan.name K))
  apply agree
  intro p hp
  simp only [inp,out]
  split
  · rw [S.seq_eq,S.seq_eq,g.link p hp e]
  · rfl

theorem accept [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G)
    (c : Covers ps ms) (h : Clear D G ms) : Dual.Literal D r G (labels G ps ms) := by
  obtain ⟨K,S,P,g⟩ := table D G ps fin
  apply PairShape.Probe.larger _ (Nat.zero_le _)
  refine ⟨K,S,fun v => bundle ps (out G P v),fun e => bundle ps (inp G P e),
    fun v => (localType g c h v).fits,inputFit g,?_,wire g⟩
  intro v x eq
  cases eq
  exact localType g c h v

end TLCA12.Offset.WalkTest
