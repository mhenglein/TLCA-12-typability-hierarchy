import FrontierResearch.Lowering.ApplicationDependency

/-! Two independently quantified operands can meet at T → T even when
their proper test types have no relation. Both use the same constant unary
constructor. The output also observes it, and so returns exactly T → T. -/
namespace FrontierResearch.Lowering.ConstantConstructorJoin

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads

/-- Under the unary binder, observe its parameter at two proper types. -/
def pair (a b : Ty) := Ty.arr (.app (.var 0) (a.rename Nat.succ)) (.app (.var 0) (b.rename Nat.succ))

def op (a b e f : Ty) := Ty.all Rigid.unary (.arr (pair a b) (pair e f))
def arg (c d : Ty) := Ty.all Rigid.unary (pair c d)
def body (a b c d e f t : Ty) := Ty.arr (op a b e f) (.arr (arg c d) (.arr t t))

theorem pair_kind (ha : F1.HasKind d a .star) (hb : F1.HasKind d b .star) :
    F1.HasKind (Rigid.unary :: d) (pair a b) .star := by
  have g : F1.HasKind (Rigid.unary :: d) (.var 0) Rigid.unary := .var rfl
  exact .arr (.app g (F1.Boundary.kind_rename ha (fun h => by simpa using h)))
    (.app g (F1.Boundary.kind_rename hb (fun h => by simpa using h)))

private abbrev constant (t : Ty) := Ty.abs .star (t.rename Nat.succ)

private theorem at_test (t x : Ty) : Conv (.app (constant t) x) t := by
  have h : Conv (.app (constant t) x) (instantiate (t.rename Nat.succ) x) := .beta
  change Conv _ ((t.rename Nat.succ).subst (oneSub x)) at h
  rwa [StateTransition.drop_rename] at h

private theorem freeze (a b t : Ty) :
    Conv (instantiate (pair a b) (constant t)) (.arr t t) :=
  .arr (at_test _ _) (at_test _ _)

/-- All six tests are arbitrary and independently chosen. Both variables
are instantiated at the same constant, before the term application. -/
theorem build (ha : F1.HasKind d a .star) (hb : F1.HasKind d b .star)
    (hc : F1.HasKind d c .star) (hj : F1.HasKind d j .star)
    (he : F1.HasKind d e .star) (hf : F1.HasKind d f .star) (ht : F1.HasKind d t .star) :
    F1.HasType d g (F1.Q010.numeral 1) (body a b c j e f t) := by
  have kk : F1.HasKind d (constant t) Rigid.unary :=
    .abs (F1.Boundary.kind_rename ht (fun h => by simpa using h))
  have kop : F1.HasKind d (op a b e f) .star := .all (.arr (pair_kind ha hb) (pair_kind he hf))
  have karg : F1.HasKind d (arg c j) .star := .all (pair_kind hc hj)
  let sq := F1.HasKind.arr ht ht
  apply F1.HasType.lam kop
  apply F1.HasType.lam karg
  have fn := F1.HasType.inst (F1.HasType.var (d := d) (g := arg c j :: op a b e f :: g)
    (i := 1) rfl kop) kk
  have x := F1.HasType.inst (F1.HasType.var (d := d) (g := arg c j :: op a b e f :: g)
    (i := 0) rfl karg) kk
  exact .app (.conv fn (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper fn)
    (.arr sq sq) (.arr (freeze a b t) (freeze e f t))) (.arr sq sq))
    (.conv x (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper x) sq
      (freeze c j t)) sq)

private abbrev params : List Kind := [.star,.star,.star,.star,.star,.star,.star]
private abbrev template := body (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def declaration := quantify params template

theorem supplier : F1.HasType [] [] (F1.Q010.numeral 1) declaration := by
  iterate 7 apply F1.HasType.gen
  exact build (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl) (.var rfl)

/-- Instantiate the closed constant-choice declaration to all six probes. -/
theorem original_lookup (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hj : HasKind outer j .star)
    (he : HasKind outer e .star) (hf : HasKind outer f .star) (ht : HasKind outer t .star) :
    HasType [] [declaration] (.var 0) (quantify outer (body a b c j e f t)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  apply close_over kp
  have vs : Arguments outer params [a,b,c,j,e,f,t] :=
    .cons ha (.cons hb (.cons hc (.cons hj (.cons he (.cons hf (.cons ht .nil))))))
  exact vs.apply (b := template) (.var (i := 0) (g := [declaration]) rfl (ProducersSyntax.omega_closed kp))

/-- The same closed declaration specializes to arbitrary Fω tests and T
under arbitrary outer kinds. It therefore serves all proper first-order callers. -/
theorem uniform (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hj : HasKind outer j .star)
    (he : HasKind outer e .star) (hf : HasKind outer f .star) (ht : HasKind outer t .star) :
    HasType [] [] (F1.Q010.numeral 1) (quantify outer (body a b c j e f t)) ∧
      ∀ {d u}, F1.FirstContext d → F1.HasKind d u .star →
        HasType d [quantify outer (body a b c j e f t)] (.var 0) u →
        F1.HasType d [declaration] (.var 0) u :=
  ApplicationDependency.of_lookup supplier (original_lookup ha hb hc hj he hf ht)

/-- Both term operands are used. The operator returns its input, and the
operand supplies an identity on a third test type. Applying E to both keeps
the chosen endofunction result. -/
theorem applied_identities (ha : F1.HasKind [] a .star) (hb : F1.HasKind [] b .star)
    (hc : F1.HasKind [] c .star) (ht : F1.HasKind [] t .star) :
    F1.HasType [] [] Term.identity (op a b a b) ∧ F1.HasType [] [] Term.identity (arg c c) ∧
      F1.HasType [] [] (.app (.app (F1.Q010.numeral 1) Term.identity) Term.identity) (.arr t t) := by
  have idf : F1.HasType [] [] Term.identity (op a b a b) :=
    .gen (.lam (pair_kind ha hb) (.var rfl (pair_kind ha hb)))
  have kg : F1.HasKind [Rigid.unary] (.var 0) Rigid.unary := .var rfl
  have z : F1.HasKind [Rigid.unary] (.app (.var 0) (c.rename Nat.succ)) .star :=
    F1.HasKind.app kg (F1.Boundary.kind_rename hc (fun h => by simp at h))
  have idx : F1.HasType [] [] Term.identity (arg c c) := .gen (.lam z (.var rfl z))
  exact ⟨idf,idx,.app (.app (build ha hb hc hc ha hb ht) idf) idx⟩

end FrontierResearch.Lowering.ConstantConstructorJoin
