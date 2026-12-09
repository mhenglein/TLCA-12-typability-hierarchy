import FrontierResearch.Lowering.GenericTraceExamples

/-! A specialized argument can be an actual identity, while the original
generic function was assigned an empty domain. The exact target arrow of
the closed client has no inhabitant. A different type for f repairs it. -/
namespace FrontierResearch.Lowering.GenericTraceBoundary

open Problem5 Problem5.Omega OmegaTrace GenericInterface GenericTrace LocalKinding
open ConversionKeys FiniteClients

private abbrev U := Rigid.unitTy
private abbrev B := Inhabitation.independentType
private abbrev M := Inhabitation.mergedType
private abbrev argX := Ty.abs .star (.var 2)
private abbrev argU := Ty.abs .star U
private abbrev x := Ty.app (.var 0) argX
private abbrev u := Ty.app (.var 0) argU

/-- S(X) = ∀H. H(const X) → H(const U). -/
def family := Ty.all Finite.highKind (.arr x u)
def argument := instantiate family U
def carrier := Ty.all .star (.arr family B)
def fixed := Ty.all .star (.arr B B)
def subject := Term.lam (.app (.var 0) Term.identity)

private theorem uk : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem bk : HasKind d B .star := .all (.all (.arr (.var rfl) (.var rfl)))
private theorem sk : HasKind [.star] family .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs uk)))
private theorem ck : HasKind [] carrier .star := .all (.arr sk bk)
private theorem rowK : HasKind [Finite.highKind] u .star := .app (.var rfl) (.abs uk)

/-- After X := U the two inputs coincide, so a closed identity supplies S(U). -/
def producer (g : List Ty) : Trace [] g Term.identity argument :=
  .gen (.lam rowK (.var rfl rowK))

def trace : Trace [] [] subject (.arr carrier B) :=
  .lam ck (.app (.inst (.var (i := 0) rfl ck) uk) (producer [carrier]))

private theorem normalForm (h : HasKind d a k) (hn : isNormal a = true) :
    ofKind h = parse d a :=
  congrArg (parse d) (key_of_normal h ((isNormal_iff a).mp hn) .refl)

theorem read_carrier : (ofKind ck).target = fixed := by rw [normalForm ck rfl]; rfl
theorem read_argument : (ofKind (kind_inst sk (d := []) uk)).target = M := by
  rw [normalForm _ rfl]
  rfl

theorem rejects : check trace = none := by
  simp only [check, trace, producer, run, generalize]
  erw [normalForm ck rfl]
  have hr : TransportFamilyRead.recover (kind_inst sk (d := []) uk) =
      TransportFamilyRead.read [] argument :=
    congrArg (TransportFamilyRead.read []) (key_of_normal _ ((isNormal_iff argument).mp rfl) .refl)
  erw [hr]
  rfl

private theorem Bk : F1.HasKind d B .star := .all (.all (.arr (.var rfl) (.var rfl)))
private theorem Uk : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem fixedKind : F1.HasKind d fixed .star := .all (.arr Bk Bk)

/-- Any putative inhabitant takes a closed polymorphic identity as argument
and returns a closed inhabitant of ∀A∀B.B→A. -/
theorem no_fixed_arrow (m : Term) : ¬ F1.HasType [] [] m (.arr fixed B) := by
  intro h
  have identity : F1.HasType [] [] Term.identity fixed := .gen (.lam Bk (.var rfl Bk))
  exact Inhabitation.no_closed_independent (.app m Term.identity) (.app h identity)

theorem source_and_empty_image :
    HasType [] [] subject (.arr carrier B) ∧
    ∀ m, ¬ F1.HasType [] [] m (ofKind (proper trace.typing)).target := by
  refine ⟨trace.typing, ?_⟩
  rw [normalForm (proper trace.typing) rfl]
  exact no_fixed_arrow

/-- A declaration quantified outside its argument arrow can use the same
proper type twice when the two source observations coincide. -/
def flexible := Ty.all .star (.all .star (.arr (.arr (.var 0) (.var 1)) B))

theorem repair : F1.HasType [] [] subject (.arr flexible B) := by
  have k : F1.HasKind [] flexible .star := .all (.all (.arr (.arr (.var rfl) (.var rfl)) Bk))
  have fn : F1.HasType [] [flexible] (.var 0) flexible := .var rfl k
  have arg : F1.HasType [] [flexible] Term.identity (.arr U U) := .lam Uk (.var rfl Uk)
  exact .lam k (.app (.inst (.inst fn Uk) Uk) arg)

end FrontierResearch.Lowering.GenericTraceBoundary
