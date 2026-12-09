import FrontierResearch.Lowering.TransportFamilyUses
import FrontierResearch.Lowering.TransportBoundary
import FrontierResearch.Lowering.LocalConflict

/-! The same inhabited scheme has one distinct observation at X = U and
two at X = U → U. Both uses occur in a single closed raw term. -/
namespace FrontierResearch.Lowering.TransportFamilyExample

open Problem5 Problem5.Omega ConversionKeys ConversionNormal LocalKinding
open FiniteClients TransportShape TransportFamily TransportFamilyUses

private abbrev u := Rigid.unitTy
private abbrev twice := Ty.arr u u
private abbrev labels := FiniteClients.twoObservations
private abbrev i : Fin labels.length := ⟨0, by decide⟩
private abbrev j : Fin labels.length := ⟨1, by decide⟩

private def args (k : Fin labels.length) : Ty :=
  if k.val = 0 then .abs .star (.var 1) else .abs .star u

private def e : Finite.SlotExpr labels := .arr (.slot i) (.arr (.slot j) (.slot i))
private theorem uk : HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem args_kind (k : Fin labels.length) : HasKind [.star] (args k) Finite.unaryKind := by
  unfold args
  split
  · exact .abs (.var rfl)
  · exact .abs uk

private def one : Use [] .star := ⟨u, uk, LocalConflict.inspect, LocalConflict.inspect_kind⟩
private def two : Use [] .star := ⟨twice, .arr uk uk, LocalConflict.inspect, LocalConflict.inspect_kind⟩

private abbrev kinds (a : Use [] .star) (k : Fin labels.length) :=
  kind_inst (args_kind k) a.parameter_kind

theorem at_one : column (kinds one) i = column (kinds one) j :=
  (same_column_iff _ _ _).mpr .refl

theorem at_two : column (kinds two) i ≠ column (kinds two) j := by
  intro eq
  have c := (same_column_iff _ _ _).mp eq
  have ni : BetaNormal (instantiate (args i) two.parameter) := (isNormal_iff _).mp rfl
  have nj : BetaNormal (instantiate (args j) two.parameter) := (isNormal_iff _).mp rfl
  have clash := (key_eq_iff (kinds two i) (kinds two j)).mpr c
  rw [key_of_normal _ ni .refl, key_of_normal _ nj .refl] at clash
  cases clash

theorem producer : HasType [] [] Term.kestrel (.all .star (scheme args e)) ∧
    F1.HasType [] [] Term.kestrel (lowScheme labels e) := by
  have left : HasKind [Finite.highKind,.star] (body args 0 (.slot i)) .star :=
    .app (.var rfl) (.abs (.var rfl))
  have right : HasKind [Finite.highKind,.star] (body args 0 (.slot j)) .star := .app (.var rfl) (.abs uk)
  exact ⟨.gen (.gen (.lam left (.lam right (.var rfl left)))),
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))⟩

/-- Both uses of the actual closed K are routed through the same lambda
parameter. The first has equal rows. The second has convertible outputs
U → U and U, respectively. -/
theorem closed_family (R : Reader) :
    HasType [] [] (.app client Term.kestrel) (.arr (.arr (one.out args e) (.arr (two.out args e) u)) u) ∧
    F1.HasType [] [] (.app client Term.kestrel)
      (.arr (.arr (translate R (one.kind args_kind e)) (.arr (translate R (two.kind args_kind e)) (translate R (uk (d := [])))))
        (translate R (uk (d := [])))) := by
  have pair := two_uses R one two e args_kind (uk (d := []))
  exact ⟨.app pair.1 producer.1, .app pair.2 producer.2⟩

theorem four_outputs :
    Conv (.app one.fn (instantiate (args i) one.parameter)) u ∧
    Conv (.app one.fn (instantiate (args j) one.parameter)) u ∧
    Conv (.app two.fn (instantiate (args i) two.parameter)) twice ∧
    Conv (.app two.fn (instantiate (args j) two.parameter)) u :=
  ⟨.trans .beta (Conv.beta (k := .star)), .trans .beta (Conv.beta (k := .star)),
   .trans .beta (Conv.beta (k := .star)), .trans .beta (Conv.beta (k := .star))⟩

end FrontierResearch.Lowering.TransportFamilyExample
