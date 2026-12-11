import FrontierResearch.Lowering.ProbePrefixes
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbePrefixReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe FreeHeadLowering ProbePrefixes ArrowPrefixes

private abbrev un := Kind.arr .star .star
private abbrev high := Kind.arr un .star
private abbrev J (k : Kind) (x : Ty) := Ty.all k (.arr (x.rename Nat.succ) (x.rename Nat.succ))
private abbrev K (k : Kind) (x : Ty) := J k (J k x)
private abbrev padded (k : Kind) := Ty.all .star (.arr (K k (.var 0)) (K k (.var 0)))
private theorem wf : ∀ a ∈ [bottom], HasKind [] a .star := by
  simpa using (show HasKind [] bottom .star from .all (.var rfl))

-- Both delayed requests really occur. Only the kind of their unused
-- quantifier differs. Check the second one directly at constructor kind.
private theorem typed {e : List Kind} : F1.HasType e [bottom] subject (padded un) := by
  let p := padded un
  let a := K un (.var 0)
  have j : F1.HasKind (.star :: e) (J un (.var 0)) .star := .all (.arr (.var rfl) (.var rfl))
  have ka : F1.HasKind (.star :: e) a .star :=
    .all (.arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl))))
  have kp : F1.HasKind e p .star := .all (.arr ka ka)
  let g := [Ty.arr p p,bottom]
  have kd : F1.HasType e g probe p := by
    let env := a :: g.map (Ty.rename Nat.succ)
    have idk : F1.HasKind (.star :: e) (.abs .star (.var 0)) un := .abs (.var rfl)
    have f : F1.HasType (.star :: e) env (.var 0) (.arr (J un (.var 0)) (J un (.var 0))) :=
      .inst (.var rfl ka) idk
    have i : F1.HasType (.star :: e) env Term.identity (J un (.var 0)) :=
      .gen (.lam (.var rfl) (.var rfl (.var rfl)))
    exact .gen (.lam ka (.app (.lam j (.var rfl ka)) (.app f i)))
  have kg : F1.HasType e [bottom] CallDichotomy.guard (.arr p p) := by
    have x : F1.HasType e [p,bottom] (.var 0) p := .var rfl kp
    have b : F1.HasKind e bottom .star := .all (.var rfl)
    have u : F1.HasKind e (J un bottom) .star := .all (.arr (.all (.var rfl)) (.all (.var rfl)))
    have arg := VacuousPrefix.add [un] ⟨inferInstance,trivial⟩ (.inst x b)
    have xx := F1.HasType.app (.inst x u) arg
    exact .lam kp (.app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl kp)) xx)
  have f : F1.HasType e g (.var 0) (.arr p p) := .var rfl (.arr kp kp)
  have z : F1.HasType e g (.var 1) bottom := .var rfl (.all (.var rfl))
  exact .app (.lam (.arr kp kp) (.app f (.app (.inst z (.arr kp kp)) (.app f kd)))) kg

example : F1.HasType [] [bottom] subject (padded .star) := FreeHeadConflict.padded

theorem different_kind (prod : HasType d g subject p) (ok : ∀ a ∈ g, HasKind d a .star)
    (u : HasType e [p] (.var 0) FreeHeadConflict.Q)
    (v : HasType e' [p] (.var 0) (padded un)) : False := by
  obtain ⟨r,all⟩ := shared prod ok
  have one : r = [.star] := identify (q := [.star]) (s := [.star])
    (a := J .star (.var 1)) (b := J .star (.var 1)) (c := K .star (.var 0)) (all u) .refl
  have two : r = [un] := identify (q := [.star]) (s := [un])
    (a := J un (.var 1)) (b := J un (.var 1)) (c := K un (.var 0)) (all v) .refl
  cases one.symm.trans two

-- The same length and multiset of kinds do not suffice either.
example : ¬ Conv (OpenObservations.quantify [.star,un] (.arr a b))
    (OpenObservations.quantify [un,.star] (.arr c d)) := by
  intro cv
  cases (parts (r := [.star,un]) (s := [un,.star]) (a := a) (b := b) (c := c) (d := d) cv).1

-- Generalize N's declaration at a genuinely higher kind, then supply a
-- constructor that takes a unary type function. The old prefix is fixed.
theorem high_use :
    CallDichotomy.Form (Pair [un]) (padded un) ∧ CallDichotomy.Form (Pair []) P := by
  have g : HasType [] [bottom] subject (.all high (padded un)) :=
    .gen (F1.Embedding.hasType_embed (typed (e := [high])))
  have k : HasKind [] (.abs un (.app (.var 0) bottom)) high := .abs (.app (.var rfl) (.all (.var rfl)))
  have u : HasType [] [.all high (padded un)] (.var 0) (padded un) :=
    .inst (.var rfl (LocalKinding.proper g)) k
  obtain ⟨r,all⟩ := shared g wf
  have eq : r = [un] := identify (q := [.star]) (s := [un])
    (a := J un (.var 1)) (b := J un (.var 1)) (c := K un (.var 0)) (all u) .refl
  obtain ⟨s,h⟩ := ArrowPrefixes.fix (ProbePrefixes.result (F1.Embedding.hasType_embed positive) wf)
  let a := Ty.arr (.var 0) (.var 0)
  have es : s = [] := identify (q := [.star]) (s := []) (a := a) (b := a)
    (c := .arr a a) h .refl
  exact ⟨eq ▸ all u,es ▸ h⟩

#print axioms typed
#print axioms high_use
#print axioms different_kind
end ProbePrefixReview
