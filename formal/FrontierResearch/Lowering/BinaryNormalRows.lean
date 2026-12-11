import FrontierResearch.Lowering.BinaryArrowWitness

/-! For unrestricted binary constructors, all four conversion tests reduce to
literal equalities between normal proper types. The only substitutions into the
two fresh witness bodies are at proper variables. -/
namespace FrontierResearch.Lowering.BinaryNormalRows
open Problem5 Problem5.Omega FiniteClients BinaryProbes ArrowObservationAlgebra

def atInputs (kg : HasKind ctx g binary) (a b : Ty) : Ty :=
  (ofKind (BinaryArrowWitness.probe_kind kg)).raw.subst (prefixSub [b,a])

private theorem probe_apply (g a b : Ty) :
    (BinaryArrowWitness.probe g).subst (prefixSub [b,a]) = eval g (a,b) := by
  have cancel : (g.rename (2 + ·)).subst (prefixSub [b,a]) = g := by
    rw [ConversionCore.tySR]
    have tail : (fun i => prefixSub [b,a] (2 + i)) = Ty.var := by
      funext i; rw [Nat.add_comm]; rfl
    rw [tail,ConversionCore.tyIdentity]
  change Ty.app (.app ((g.rename (2 + ·)).subst (prefixSub [b,a])) a) b = _
  rw [cancel]; rfl

theorem evaluate (kg : HasKind ctx g binary) (ka : HasKind ctx a .star) (kb : HasKind ctx b .star) :
    Conv (eval g (a,b)) (atInputs kg (ofKind ka).raw (ofKind kb).raw) := by
  have cv := Rigid.raw_sub (toNormal (BinaryArrowWitness.probe_kind kg))
    (prefixSub [(ofKind kb).raw,(ofKind ka).raw])
  rw [probe_apply] at cv
  exact (Conv.app (.app .refl (toNormal ka)) (toNormal kb)).trans cv

theorem normal (kg : HasKind ctx g binary) (na : ConversionNormal.BetaNormal a)
    (nb : ConversionNormal.BetaNormal b) : ConversionNormal.BetaNormal (atInputs kg a b) := by
  let fresh := ofKind (BinaryArrowWitness.probe_kind kg)
  apply LocalSubstitution.normal_sub fresh.normal fresh.kind
  intro i j hj
  cases i with
  | zero => exact ⟨nb,fun ne => False.elim (ne (Option.some.inj hj).symm)⟩
  | succ i =>
    cases i with
    | zero => exact ⟨na,fun ne => False.elim (ne (Option.some.inj hj).symm)⟩
    | succ i => exact ⟨.var,fun _ _ _ eq => by cases eq⟩

theorem row_iff (kg : HasKind ctx g binary) (ky : HasKind ctx y binary)
    (ka : HasKind ctx a .star) (kb : HasKind ctx b .star)
    (kc : HasKind ctx c .star) (kd : HasKind ctx d .star) :
    Conv (eval g (a,b)) (eval y (c,d)) ↔
      atInputs kg (ofKind ka).raw (ofKind kb).raw = atInputs ky (ofKind kc).raw (ofKind kd).raw := by
  have l := evaluate kg ka kb
  have r := evaluate ky kc kd
  refine ⟨fun eq => ObserverPairs.same_normal (normal kg (ofKind ka).normal (ofKind kb).normal)
    (normal ky (ofKind kc).normal (ofKind kd).normal) (l.sym.trans (eq.trans r)),?_⟩
  intro eq; exact l.trans (eq ▸ r.sym)

theorem result_iff (kg : HasKind ctx g binary) (ka : HasKind ctx a .star) (kb : HasKind ctx b .star)
    (kt : HasKind ctx t .star) : Conv (eval g (a,b)) t ↔
      atInputs kg (ofKind ka).raw (ofKind kb).raw = (ofKind kt).raw := by
  have l := evaluate kg ka kb
  have r := toNormal kt
  refine ⟨fun eq => ObserverPairs.same_normal (normal kg (ofKind ka).normal (ofKind kb).normal)
    (ofKind kt).normal (l.sym.trans (eq.trans r)),?_⟩
  intro eq; exact l.trans (eq ▸ r.sym)

def row (v : Fin 14 → Ty) (proper : ∀ i, HasKind ctx (v i) .star)
    (kg : HasKind ctx g binary) (i j : Fin 14) :=
  atInputs kg (ofKind (proper i)).raw (ofKind (proper j)).raw

/-- Source inversion now exposes only equalities of finite syntax trees.
The quantified witnesses range over every well-kinded binary Fω function. -/
theorem source_iff {v : Fin 14 → Ty} (proper : ∀ i, HasKind ctx (v i) .star) :
    HasType ctx [] (F1.Q010.numeral 1) (BinaryRepresentations.body v) ↔
      ∃ (g y : Ty) (kg : HasKind ctx g binary) (ky : HasKind ctx y binary),
        row v proper kg 0 1 = row v proper ky 4 5 ∧ row v proper kg 2 3 = row v proper ky 6 7 ∧
        row v proper kg 8 9 = (ofKind (proper 12)).raw ∧ row v proper kg 10 11 = (ofKind (proper 13)).raw := by
  have kind : HasKind ctx (BinaryRepresentations.body v) .star := by apply source_kind <;> apply proper
  unfold BinaryRepresentations.body at kind ⊢
  rw [BinaryProbes.source_iff kind]
  constructor <;> rintro ⟨g,y,kg,ky,ac,bd,px,qz⟩ <;> refine ⟨g,y,kg,ky,?_,?_,?_,?_⟩
  · exact (row_iff kg ky (proper 0) (proper 1) (proper 4) (proper 5)).mp ac
  · exact (row_iff kg ky (proper 2) (proper 3) (proper 6) (proper 7)).mp bd
  · exact (result_iff kg (proper 8) (proper 9) (proper 12)).mp px
  · exact (result_iff kg (proper 10) (proper 11) (proper 13)).mp qz
  · exact (row_iff kg ky (proper 0) (proper 1) (proper 4) (proper 5)).mpr ac
  · exact (row_iff kg ky (proper 2) (proper 3) (proper 6) (proper 7)).mpr bd
  · exact (result_iff kg (proper 8) (proper 9) (proper 12)).mpr px
  · exact (result_iff kg (proper 10) (proper 11) (proper 13)).mpr qz

end FrontierResearch.Lowering.BinaryNormalRows
