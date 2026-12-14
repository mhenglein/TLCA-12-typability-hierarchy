import TLCA12.PairShapeProbeCut

/-! A two-step walk supplies two simultaneous cuts. Unused arguments
are filled at bottom. All original program occurrences keep their
types up to the action and conversion. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

def Blocked (D : Alphabet X) [DecidableEq X] (G : Diagram V E X) :=
  ∀ v f, f ∈ G.slots v → ∀ e, e ∈ G.slots (G.src f) →
    ¬ Compatible D (G.take e) (G.give f)

private def replaceAt (i : Nat) (t : Tm) (k : Nat) : Tm :=
  if k = i then t else .var 0

private theorem fill {T : Con K .star} (fit : T.Fits r) :
    Ranked r [bot K] (.var 0) T := .inst T (.var rfl botFits) fit

variable {S : Action D r K} {A : V → Con K .star} {B : E → Con K .star}

private theorem insert (h : Realizes G (labels G.d) S A B)
    (atI : (G.slots v)[i]? = some e) (q : List X) {t : Tm}
    (arg : Ranked r [bot K] t (S.run (G.give e ++ q) (A (G.src e)))) :
    Ranked r [bot K] ((program G.d v).sub (replaceAt i t))
      (S.run (G.take e ++ q) (A v)) := by
  have use := act (h.edge e) S q
  rw [← S.apply_append,← S.apply_append] at use
  have ready : Ranked r [bot K] t (S.run (G.take e ++ q) (B e)) := by
    apply use.cut (fun _ => t)
    intro k U look _
    cases k with
    | zero => cases look; exact arg
    | succ k => simp at look
  have term := (h.term v _ rfl).sub (S.seq (G.take e ++ q)) (S.bound _)
  rw [S.seq_eq] at term
  apply term.cut
  intro k U look fit
  unfold replaceAt
  split
  · rename_i eq
    subst k
    simp only [List.getElem?_map,atI,Option.map_some,S.seq_eq,Option.some.injEq] at look
    exact look ▸ ready
  · exact fill fit

theorem reject [DecidableEq X] (h : At D r G (labels G.d)) : Blocked D G := by
  obtain ⟨K,S,A,B,g⟩ := h
  intro v f hf e he cmp
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨a,b,eq,_⟩ := Return.join cmp
  have source := (g.term (G.src e) _ rfl).sub (S.seq (G.give e ++ a)) (S.bound _)
  rw [S.seq_eq] at source
  have first := source.cut (Δ := [bot K]) (fun _ => .var 0) (fun _ _ _ fit => fill fit)
  have middle := insert g hj a first
  have last := insert g hi b (middle.conv (S.congr eq _) (S.fit _ (g.out _)))
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  exact clash (positions.mpr ⟨f,hi,lt⟩)
    (u := G.src f) (w := G.src e) (j := j) (by simpa [Diagram.d] using lt)
    (τ := replaceAt j ((program G.d (G.src e)).sub (fun _ => .var 0))) (ξ := fun _ => .var 0)
    (by simp [replaceAt]) (by simp [replaceAt]) last

end TLCA12.Offset.PairShape.Probe
