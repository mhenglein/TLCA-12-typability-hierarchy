import FrontierResearch.Lowering.FlagReader

/-! Same-term exchange for arbitrary finite families of closed monomorphic
unary constructors, with any ordinary arrow expression as result. -/
namespace FrontierResearch.Lowering.FiniteProducer

open Problem5 Problem5.Omega MonomorphicObservation SchemeObservation ObserverPairs

/-- A closed source derivation gives the same subject at any compatible
vector of proper results. The result types can have free kind variables. -/
theorem at_outputs {g answers : Fin n → Ty} (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, ForallFree (g i)) (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star)
    (out : ∀ i, HasKind d (answers i) .star)
    (agree : ∀ i j, Conv (g i) (g j) → Conv (answers i) (answers j))
    (h : HasType [] [] m (source g e)) : HasType d [] m (e.subst (LocalColumns.atIndex answers)) :=
  FiniteClassifier.at_outputs FlagReader.machine hk mono oe he out agree h

/-- Source and independent schemes type exactly the same closed subjects in
Fω. Inputs may contain constructor redexes. The distinctness test uses β. -/
theorem closed_iff {g : Fin n → Ty} (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, ForallFree (g i)) (separate : ∀ i j, Conv (g i) (g j) → i = j)
    (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star) :
    HasType [] [] m (source g e) ↔ HasType [] [] m (independent n e) :=
  FiniteClassifier.closed_iff FlagReader.machine hk mono separate oe he

private def threeNormal (i : Fin 3) : Ty :=
  if i.val = 0 then .abs .star (.var 0)
  else if i.val = 1 then .abs .star (.arr (.var 0) (.var 0))
  else .abs .star (.arr (.arr (.var 0) (.var 0)) (.var 0))

/-- The third constructor contains a redex. Its normal form has two
arrows, nested on the left. -/
def three (i : Fin 3) : Ty :=
  if i.val = 2 then .app (.abs Finite.unaryKind (.var 0)) (threeNormal i) else threeNormal i

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem three_kind (i) : HasKind [] (three i) Finite.unaryKind := by
  rcases three_cases i with rfl | rfl | rfl
  · exact .abs (.var rfl)
  · exact .abs (.arr (.var rfl) (.var rfl))
  · exact .app (.abs (.var rfl)) (.abs (.arr (.arr (.var rfl) (.var rfl)) (.var rfl)))

private theorem mono_three (i) : ForallFree (three i) := by
  rcases three_cases i with rfl | rfl | rfl <;> simp +decide [three, threeNormal, ForallFree]

private theorem normalize_three (i : Fin 3) : Conv (three i) (threeNormal i) := by
  unfold three
  split
  · exact .beta
  · exact .refl

private theorem normal_three (i : Fin 3) : ConversionNormal.BetaNormal (threeNormal i) := by
  rcases three_cases i with rfl | rfl | rfl
  · exact .abs .var
  · exact .abs (.arr .var .var)
  · exact .abs (.arr (.arr .var .var) .var)

private theorem separate_three (i j : Fin 3) (h : Conv (three i) (three j)) : i = j := by
  have eq := same_normal (normal_three i) (normal_three j) ((normalize_three i).sym.trans (h.trans (normalize_three j)))
  exact (by decide : ∀ i j : Fin 3, threeNormal i = threeNormal j → i = j) i j eq

def firstOfThree : Ty := .arr (.var 0) (.arr (.var 1) (.arr (.var 2) (.var 0)))

def testTerm : Term := .app (.lam (.lam (.lam (.lam (.var 2))))) Term.identity

/-- A source derivation built directly with one observer H and three
different argument types, prior to running the exchange theorem. -/
theorem test_source : HasType [] [] testTerm (source three firstOfThree) := by
  let k := inputs_kind three_kind
  have idty : HasType [Finite.highKind] [] Term.identity Rigid.unitTy :=
    HasType.gen (g := []) (.lam (.var rfl) (.var rfl (.var rfl)))
  apply HasType.gen (g := [])
  exact .app (.lam (LocalKinding.proper idty)
    (.lam (k 0) (.lam (k 1) (.lam (k 2) (.var rfl (k 0)))))) idty

/-- An actual non-normal program and an actual non-normal input pass
through the forward implication together. -/
theorem test_independent : HasType [] [] testTerm (independent 3 firstOfThree) := by
  apply (closed_iff three_kind mono_three separate_three (.arr .var (.arr .var (.arr .var .var)))
    (.arr (.var rfl) (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))).mp
  exact test_source

end FrontierResearch.Lowering.FiniteProducer
