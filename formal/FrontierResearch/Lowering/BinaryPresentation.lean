import FrontierResearch.Lowering.BinaryRepresentations

/-! Recover the binary source from a finite first-order signature. A symbol
has any number of proper inputs and can denote an arbitrary Fω computation
at that kind, including a computation which binds further constructors. -/
namespace FrontierResearch.Lowering.BinaryPresentation
open Problem5 Problem5.Omega BinaryRepresentations GenericInterfaceSelectors FiniteClients OpenObservations

def operationKind : Nat → Kind
  | 0 => .star
  | k + 1 => .arr .star (operationKind k)

instance firstOperation (n : Nat) : F1.FirstKind (operationKind n) := by
  induction n with
  | zero => exact (inferInstance : F1.FirstKind .star)
  | succ n ih => exact (inferInstance : F1.FirstKind (.arr .star (operationKind n)))

def signature (arities : List Nat) := arities.map operationKind

/-- k is the number of arguments still needed; the n formal arguments are proper. -/
inductive Expr (arities : List Nat) (n : Nat) : Nat → Type where
  | arg (i : Fin n) : Expr arities n 0
  | op (i : Fin arities.length) : Expr arities n (arities.get i)
  | ap : Expr arities n (k+1) → Expr arities n 0 → Expr arities n k
  | arr : Expr arities n 0 → Expr arities n 0 → Expr arities n 0

def Expr.eval (p : Expr ar n k) (ops : Fin ar.length → Ty) (v : Fin n → Ty) : Ty :=
  match p with
  | .arg i => v i
  | .op i => ops i
  | .ap f a => .app (f.eval ops v) (a.eval ops v)
  | .arr a b => .arr (a.eval ops v) (b.eval ops v)

def Expr.bind (p : Expr ar n k) (v : Fin n → Expr ar m 0) : Expr ar m k :=
  match p with
  | .arg i => v i
  | .op i => .op i
  | .ap f a => .ap (f.bind v) (a.bind v)
  | .arr a b => .arr (a.bind v) (b.bind v)

theorem Expr.eval_bind (p : Expr ar n k) (v : Fin n → Expr ar m 0)
    (ops : Fin ar.length → Ty) (args : Fin m → Ty) :
    (p.bind v).eval ops args = p.eval ops (fun i => (v i).eval ops args) := by
  induction p <;> simp_all only [bind,eval]

theorem Expr.eval_sub (p : Expr ar n k) (ops : Fin ar.length → Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (p.eval ops v).subst s = p.eval (fun i => (ops i).subst s) (fun i => (v i).subst s) := by
  induction p <;> simp_all only [eval,Ty.subst]

theorem Expr.low_kind (p : Expr ar n k) (ops : ∀ i, F1.HasKind d (symbols i) (operationKind (ar.get i)))
    (args : ∀ i, F1.HasKind d (v i) .star) : F1.HasKind d (p.eval symbols v) (operationKind k) := by
  induction p with
  | arg i => exact args i
  | op i => exact ops i
  | ap _ _ f x => exact .app f x
  | arr _ _ a b => exact .arr a b

private def symbol {ar : List Nat} (i : Fin ar.length) : Ty := .var i.val

private theorem symbol_kind {ar : List Nat} (i : Fin ar.length) :
    F1.HasKind (signature ar) (symbol i) (operationKind (ar.get i)) :=
  .var (by simp [signature,i.isLt,List.get_eq_getElem])

private theorem firstSig (ar : List Nat) : F1.FirstContext (signature ar) := by
  induction ar with
  | nil => exact True.intro
  | cons n ar ih => exact ⟨firstOperation n,ih⟩

/-- Abstract the two formal inputs of a constructor expression. Its other
variables name only operations of the surrounding first-order signature. -/
def witness (p : Expr ar 2 0) : Ty :=
  abstractArgs 2 (p.eval (fun i => .var (2 + i.val)) (fun i => .var i.val))

private theorem witness_kind (p : Expr ar 2 0) :
    F1.HasKind (signature ar) (witness p) BinaryProbes.binary := by
  apply abstract_kind (n := 2) (k := .star)
  apply p.low_kind
  · intro i
    apply F1.HasKind.var
    simpa [Nat.add_comm,List.getElem?_append] using
      (show (signature ar)[i.val]? = some (operationKind (ar.get i)) from
        by simp [signature,i.isLt,List.get_eq_getElem])
  · intro i
    apply F1.HasKind.var
    have lt := i.isLt
    obtain h | h : i.val = 0 ∨ i.val = 1 := by omega
    all_goals rw [h]; rfl

theorem witness_at (p : Expr ar 2 0) (v : Fin 2 → Ty) :
    Conv (applyVector (witness p) v) (p.eval symbol v) := by
  have beta := apply_abstract [v 0,v 1] (p.eval (fun i => .var (2 + i.val)) (fun i => .var i.val))
  refine beta.trans ?_
  rw [p.eval_sub]
  have ops : (fun i : Fin ar.length => (Ty.var (2 + i.val)).subst (prefixSub [v 0,v 1])) = symbol := by
    funext i; rw [Nat.add_comm]; rfl
  have args : (fun i : Fin 2 => (Ty.var i.val).subst (prefixSub [v 0,v 1])) = v := by
    funext i; exact LocalColumns.atIndex_eq v i
  rw [ops,args]
  exact .refl

/-- Four literal equalities of first-order expressions, before any symbol
is interpreted. Matching paths can cross between the constructors. -/
def Agrees (row : Fin 14 → Expr ar 0 0) (g y : Expr ar 2 0) : Prop :=
  g.bind (inputs row 0 1) = y.bind (inputs row 4 5) ∧
  g.bind (inputs row 2 3) = y.bind (inputs row 6 7) ∧
  g.bind (inputs row 8 9) = row 12 ∧ g.bind (inputs row 10 11) = row 13

/-- The finite expression trees determine the declaration before the meanings
of their symbols, the ambient kind context, or any caller are chosen. -/
def declaration (row : Fin 14 → Expr ar 0 0) :=
  quantify (signature ar) (BinaryRepresentations.body (fun i => (row i).eval symbol Fin.elim0))

/-- Each stored symbol is instantiated at its original Fω operation.
Only the arities and shared expression trees constrain the signature. -/
theorem uniform {v : Fin 14 → Ty} (proper : ∀ i, HasKind outer (v i) .star)
    (row : Fin 14 → Expr ar 0 0) (g y : Expr ar 2 0) (ok : Agrees row g y)
    (args : DomainHeads.Arguments outer (signature ar) actual)
    (restore : ∀ i, Conv ((row i).eval (fun j => prefixSub actual j.val) Fin.elim0) (v i)) :
    F1.HasType [] [] (F1.Q010.numeral 1) (declaration row) ∧
      HasType [] [declaration row] (.var 0) (quantify outer (BinaryRepresentations.body v)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (BinaryRepresentations.body v)] (.var 0) t →
          F1.HasType d [declaration row] (.var 0) t := by
  let low (i : Fin 14) := (row i).eval symbol Fin.elim0
  have properLow (i) : F1.HasKind (signature ar) (low i) .star :=
    (row i).low_kind symbol_kind (fun i => i.elim0)
  have atPair (f : Expr ar 2 0) (i j) :
      Conv (BinaryProbes.eval (witness f) (low i,low j))
        ((f.bind (inputs row i j)).eval symbol Fin.elim0) := by
    rw [f.eval_bind]
    have argEq : (fun s => (inputs row i j s).eval symbol Fin.elim0) = inputs low i j := by
      funext s; simp only [inputs]; split <;> rfl
    rw [argEq]
    exact witness_at f (inputs low i j)
  obtain ⟨ac,bd,px,qz⟩ := ok
  have app : F1.HasType (signature ar) [] (F1.Q010.numeral 1) (BinaryRepresentations.body low) := by
    apply BinaryProbes.build_first (g := witness g) (y := witness y)
    all_goals first | apply properLow | apply witness_kind | skip
    · exact (atPair g 0 1).trans (ac ▸ (atPair y 4 5).sym)
    · exact (atPair g 2 3).trans (bd ▸ (atPair y 6 7).sym)
    · simpa only [px,low] using atPair g 8 9
    · simpa only [qz,low] using atPair g 10 11
  let p := quantify (signature ar) (BinaryRepresentations.body low)
  have supply : F1.HasType [] [] (F1.Q010.numeral 1) p := QuantifiedClients.close_supplier (firstSig ar) app
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supply)
  have lookup : HasType [] [p] (.var 0) (quantify outer (BinaryRepresentations.body v)) := by
    apply close_over kp
    have use := args.apply (b := BinaryRepresentations.body low)
      (HasType.var (i := 0) (g := [p]) rfl (ProducersSyntax.omega_closed kp))
    have converted (i : Fin 14) : Conv ((low i).subst (prefixSub actual)) (v i) := by
      unfold low
      rw [Expr.eval_sub]
      have empty : (fun i : Fin 0 => (Fin.elim0 i : Ty).subst (prefixSub actual)) = Fin.elim0 := by
        funext i; exact i.elim0
      rw [empty]; exact restore i
    unfold BinaryRepresentations.body at use ⊢
    rw [BinaryProbes.source_subst] at use
    apply HasType.conv use
    · apply BinaryProbes.source_congr <;> apply converted
    · apply BinaryProbes.source_kind <;> apply proper
  exact ⟨supply,lookup,(ApplicationDependency.of_lookup supply lookup).2⟩

end FrontierResearch.Lowering.BinaryPresentation
