import FrontierResearch.Lowering.ArrowPrefixes
import FrontierResearch.Lowering.FixedConsumer

/-! Δ = λy.y y cannot take an input whose type starts directly
with an arrow, even in Fω. At that input, both occurrences of y use
one declaration. Its normalized arrow depth survives every lookup.
The argument would need exactly one fewer arrow than the operator. -/
namespace FrontierResearch.Lowering.ProbeSelfObstruction

open Problem5 Problem5.Omega
open ArrowPrefixes LookupNormalForm ConversionNormal
open LocalKinding ConversionKeys

private def depth : Ty → Nat
  | .arr a _ => depth a + 1
  | .all _ b => depth b
  | _ => 0

private theorem depth_rename (t : Ty) (f : Nat → Nat) :
    depth (t.rename f) = depth t := by
  induction t generalizing f <;> simp_all [Ty.rename, depth]

private theorem rigid
    (read : Elim d a t) (shape : Conv a (.arr u v)) :
    Conv t (.arr u v) := by
  induction read with
  | base => exact shape
  | inst _ _ ih => exact (NormalInversion.arrow_not_all ih.sym).elim
  | conv _ cv _ ih => exact cv.sym.trans ih

/-- A lookup from an arrow declaration still ends at an arrow.  Generalising
the declaration only wraps its renamed copy in universals, which do not alter
the first arrow depth. -/
private theorem size
    (read : NormalUse d a t) (shape : Conv a (.arr u v))
    (nu : BetaNormal u) (nv : BetaNormal v) :
    ∃ m, BetaNormal m ∧ Conv t m ∧ depth m = depth u + 1 := by
  induction read generalizing u v with
  | elim e => exact ⟨_, .arr nu nv, rigid e shape, rfl⟩
  | @gen q d a b t _ cv _ ih =>
    obtain ⟨m, nm, body, le⟩ :=
      ih (u := u.rename Nat.succ) (v := v.rename Nat.succ)
        (ConversionNormal.convRename shape Nat.succ)
        (ConversionNormal.normalRename nu _) (ConversionNormal.normalRename nv _)
    exact ⟨_, .all nm, cv.sym.trans (.all body), by
      simpa [depth, depth_rename] using le⟩

theorem impossible
    (h : HasType d g Term.selfApp t) (shape : Pair [] t t) : False := by
  obtain ⟨s, t', cv, a, b, ab⟩ := shape
  change Conv t (.arr s t') at cv
  change Conv s (.arr a b) at ab

  let nt := key (proper h)
  obtain ⟨_, l, r⟩ := ConversionCore.convJoin (cv.sym.trans nt.property.2)
  obtain ⟨i, j, eq, _, _⟩ := TraceLowering.star_arrow l
  have root : nt.val = .arr i j :=
    (ConversionNormal.normalStarEq nt.property.1 r).symm.trans eq
  have typed : HasType d g Term.selfApp (.arr i j) :=
    root ▸ HasType.conv h nt.property.2 (key_kind (proper h))
  have outer : Conv (.arr i j) (.arr s t') :=
    root ▸ nt.property.2.sym.trans cv
  obtain ⟨x, _, body, dom, _⟩ := NormalInversion.arrow_lambda typed
  have direct := dom.trans ((RigidAtoms.conv_arr_parts outer).1.trans ab)

  obtain ⟨u, v, fn, arg⟩ := ApplicationResultRead.operands body
  have input := proper arg
  have output := LocalTrace.right (proper fn)
  have argShape : Conv x (.arr u v) := by
    have use := LookupNormalForm.of_hasType fn rfl rfl
    cases use with
    | gen _ eq _ => exact (NormalInversion.arrow_not_all eq.sym).elim
    | elim e => exact direct.trans (rigid e direct).sym
  have normal := argShape.trans
    (.arr (ConversionKeys.key input).property.2 (ConversionKeys.key output).property.2)
  obtain ⟨m, hm, cm, eq⟩ :=
    size (LookupNormalForm.of_hasType arg rfl rfl) normal
      (ConversionKeys.key input).property.1 (ConversionKeys.key output).property.1
  rw [LocalKinding.key_of_normal input hm cm] at eq
  omega

end FrontierResearch.Lowering.ProbeSelfObstruction
