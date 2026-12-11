import FrontierResearch.Lowering.ArrowObservationAlgebra
import FrontierResearch.Lowering.BinaryProbes

/-! A common representation of both binary witnesses gives a declaration of the
same raw application. Its instantiation recovers all fourteen source types. -/
namespace FrontierResearch.Lowering.BinaryRepresentations
open Problem5 Problem5.Omega ArrowObservationAlgebra OpenObservations

/-- The six pairs occur in the order A, B, C, D, P, Q; X and Z are the two final slots. -/
def body (v : Fin 14 → Ty) : Ty :=
  BinaryProbes.source (v 0,v 1) (v 2,v 3) (v 4,v 5) (v 6,v 7)
    (v 8,v 9) (v 10,v 11) (v 12) (v 13)

theorem arguments_kind {v : Fin 14 → Ty} (h : HasKind ctx (body v) .star) :
    ∀ i, HasKind ctx (v i) .star := by
  obtain ⟨a,b,c,d,e,f,g,j,k,l,m,n,x,z⟩ := BinaryProbes.kinds h
  intro ⟨i,bound⟩
  repeat (rcases i with _ | i <;> first | assumption | omega | skip)

/-- De Bruijn slot zero is the argument applied last. -/
def inputs (v : Fin 14 → α) (first last : Fin 14) (slot : Fin 2) : α :=
  if slot.val = 0 then v last else v first

/-- The four equations visible at the application. No relation between the
two forms and no bound on their number of argument occurrences is assumed. -/
def Fits (v : Fin 14 → Ty) (g y : Form ctx 2) : Prop :=
  Conv (g.run (inputs v 0 1)) (y.run (inputs v 4 5)) ∧
  Conv (g.run (inputs v 2 3)) (y.run (inputs v 6 7)) ∧
  Conv (g.run (inputs v 8 9)) (v 12) ∧ Conv (g.run (inputs v 10 11)) (v 13)

private theorem pointwise {R : α → β → Prop} (v : Fin 14 → α) (w : Fin 14 → β)
    (h : ∀ i, R (v i) (w i)) (i j : Fin 14) (s : Fin 2) :
    R (inputs v i j s) (inputs w i j s) := by simp only [inputs]; split <;> apply h

private theorem allInputs {P : α → Prop} (v : Fin 14 → α) (h : ∀ i, P (v i))
    (i j : Fin 14) (s : Fin 2) : P (inputs v i j s) := by
  simp only [inputs]; split <;> apply h

private theorem stars (n : Nat) : F1.FirstContext (List.replicate n .star) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨inferInstance,ih⟩

private theorem body_congr (h : ∀ i, Conv (v i) (w i)) : Conv (body v) (body w) := by
  apply BinaryProbes.source_congr <;> apply h

private theorem body_kind (h : ∀ i, HasKind ctx (v i) .star) : HasKind ctx (body v) .star := by
  apply BinaryProbes.source_kind <;> apply h

/-- The declaration is chosen from the source alone. It replays the original
Fω declaration and serves every F₁ request, in every first-order kind context. -/
theorem uniform {v : Fin 14 → Ty} (proper : ∀ i, HasKind outer (v i) .star)
    {g y : Form outer 2} (fits : Fits v g y) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) (quantify outer (body v)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (body v)] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  let norm (i : Fin 14) := ofKind (proper i)
  let w (i : Fin 14) := (norm i).raw
  have cv (i) : Conv (v i) (w i) := toNormal (proper i)
  have cvRun (f : Form outer 2) (i j) :
      Conv (f.run (inputs v i j)) (f.run (inputs w i j)) :=
    f.run_congr (pointwise v w cv i j)
  have nRun (f : Form outer 2) (i j) : ConversionNormal.BetaNormal (f.run (inputs w i j)) :=
    f.run_normal (allInputs w (fun s => (norm s).normal) i j)
  obtain ⟨ac,bd,px,qz⟩ := fits
  have agree (f h : Form outer 2) (i j k l)
      (e : Conv (f.run (inputs v i j)) (h.run (inputs v k l))) :
      f.run (inputs w i j) = h.run (inputs w k l) :=
    ObserverPairs.same_normal (nRun f i j) (nRun h k l)
      ((cvRun f i j).sym.trans (e.trans (cvRun h k l)))
  have output (i j k) (e : Conv (g.run (inputs v i j)) (v k)) :
      g.run (inputs w i j) = w k :=
    ObserverPairs.same_normal (nRun g i j) (norm k).normal
      ((cvRun g i j).sym.trans (e.trans (cv k)))
  obtain ⟨table,args,points,forms⟩ := finite_table (List.ofFn norm) [g,y]
  let low (i : Fin 14) := encode table (w i)
  have slot (i : Fin 14) := points (norm i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have isProper (i) : F1.HasKind (params table) (low i) .star := (slot i).1
  have back (i : Fin 14) : (low i).subst (FiniteClients.prefixSub table) = w i := (slot i).2
  have fg := forms g (by simp)
  have fy := forms y (by simp)
  have atPair (f : Form outer 2) (hf : f ∈ [g,y]) (i j : Fin 14) :
      Conv (BinaryProbes.eval (f.low table) (low i,low j))
        (encode table (f.run (inputs w i j))) := by
    exact (forms f hf).2 (inputs w i j)
  have left (i j) := atPair g (by simp) i j
  have right (i j) := atPair y (by simp) i j
  have app : F1.HasType (params table) [] (F1.Q010.numeral 1) (body low) := by
    apply BinaryProbes.build_first (g := g.low table) (y := y.low table)
    all_goals first | apply isProper | exact fg.1 | exact fy.1 | skip
    · exact (left 0 1).trans ((agree g y 0 1 4 5 ac) ▸ (right 4 5).sym)
    · exact (left 2 3).trans ((agree g y 2 3 6 7 bd) ▸ (right 6 7).sym)
    · simpa only [low, output 8 9 12 px] using left 8 9
    · simpa only [low, output 10 11 13 qz] using left 10 11
  let p := quantify (params table) (body low)
  have supplier : F1.HasType [] [] (F1.Q010.numeral 1) p :=
    QuantifiedClients.close_supplier (stars table.length) app
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  have lookup : HasType [] [p] (.var 0) (quantify outer (body v)) := by
    apply close_over kp
    have use := args.apply (b := body low)
      (HasType.var (i := 0) (g := [p]) rfl (ProducersSyntax.omega_closed kp))
    have subst : (body low).subst (FiniteClients.prefixSub table) = body w := by
      unfold body
      rw [BinaryProbes.source_subst]
      simp only [back]
    rw [subst] at use
    exact .conv use (body_congr (fun i => (cv i).sym)) (body_kind proper)
  exact ⟨p,supplier,lookup,(ApplicationDependency.of_lookup supplier lookup).2⟩

end FrontierResearch.Lowering.BinaryRepresentations
