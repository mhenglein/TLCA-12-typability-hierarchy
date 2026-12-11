import FrontierResearch.Lowering.CanonicalCutSubstitution
import FrontierResearch.Lowering.BinaryPresentation

/-! Finite expressions with syntactic operation names. Their list of names is
chosen after the two witnesses and the source types are known. -/
namespace FrontierResearch.Lowering.OperationExpressions
open Problem5 Problem5.Omega CanonicalCuts BinaryPresentation

abbrev Key := Operation × Nat

/-- At kind k, the expression still expects k proper inputs. The number of
children belonging to a name is recorded explicitly for finite reindexing. -/
inductive Code (n : Nat) : Nat → Type where
  | arg (i : Fin n) : Code n 0
  | name (op : Operation) (arity : Nat) : Code n arity
  | ap : Code n (k+1) → Code n 0 → Code n k

def Code.bind (c : Code n k) (v : Fin n → Code m 0) : Code m k :=
  match c with
  | .arg i => v i
  | .name op j => .name op j
  | .ap f a => .ap (f.bind v) (a.bind v)

def Code.eval (c : Code n k) (meaning : Key → Ty) (v : Fin n → Ty) : Ty :=
  match c with
  | .arg i => v i
  | .name op j => meaning (op,j)
  | .ap f a => .app (f.eval meaning v) (a.eval meaning v)

def Code.names : Code n k → List Key
  | .arg _ => []
  | .name op j => [(op,j)]
  | .ap f a => f.names ++ a.names

abbrev arities (keys : List Key) := keys.map Prod.snd

private def index (keys : List Key) (key : Key) (mem : key ∈ keys) : Fin (arities keys).length :=
  ⟨keys.idxOf key,by simpa [arities] using List.idxOf_lt_length_iff.mpr mem⟩

private theorem arity_index (keys : List Key) (key : Key) (mem : key ∈ keys) :
    (arities keys).get (index keys key mem) = key.2 := by
  simp [index,arities,List.get_eq_getElem,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)]

private def slot (keys : List Key) (key : Key) (mem : key ∈ keys) : Expr (arities keys) n key.2 :=
  arity_index keys key mem ▸ Expr.op (n := n) (index keys key mem)

private theorem slot_bind (keys : List Key) (key : Key) (mem : key ∈ keys)
    (v : Fin n → Expr (arities keys) m 0) :
    (slot keys key mem).bind v = slot keys key mem := by
  unfold slot
  have general (j : Fin (arities keys).length) (k : Nat) (eq : (arities keys).get j = k) :
      (eq ▸ Expr.op (n := n) j : Expr (arities keys) n k).bind v =
        (eq ▸ Expr.op (n := m) j : Expr (arities keys) m k) := by cases eq; rfl
  exact general _ _ _

def Code.lower (c : Code n k) (keys : List Key) (mem : c.names ⊆ keys) : Expr (arities keys) n k :=
  match c with
  | .arg i => .arg i
  | .name op j => slot keys (op,j) (mem (.head _))
  | .ap f a => .ap (f.lower keys (fun _ h => mem (List.mem_append_left _ h)))
    (a.lower keys (fun _ h => mem (List.mem_append_right _ h)))

/-- Substitution keeps every operation used by the open expression. -/
theorem Code.names_subset_bind (c : Code n k) (v : Fin n → Code m 0) :
    c.names ⊆ (c.bind v).names := by
  induction c with
  | arg i => exact List.nil_subset _
  | name op j => exact fun _ h => h
  | ap f a hf ha =>
    intro key mem
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_append_left _ (hf left)
    · exact List.mem_append_right _ (ha right)

theorem Code.names_bind (c : Code n k) (v : Fin n → Code m 0) (hc : c.names ⊆ keys)
    (hv : ∀ i, (v i).names ⊆ keys) : (c.bind v).names ⊆ keys := by
  induction c with
  | arg i => exact hv i
  | name => exact hc
  | ap f a lf la =>
    exact List.append_subset.mpr ⟨lf (fun _ h => hc (List.mem_append_left _ h)),
      la (fun _ h => hc (List.mem_append_right _ h))⟩

theorem Code.lower_bind (c : Code n k) (v : Fin n → Code m 0) (hc : c.names ⊆ keys)
    (hv : ∀ i, (v i).names ⊆ keys) :
    (c.lower keys hc).bind (fun i => (v i).lower keys (hv i)) =
      (c.bind v).lower keys (c.names_bind v hc hv) := by
  induction c with
  | arg => rfl
  | name op j => exact slot_bind keys (op,j) _ _
  | ap f a lf la =>
    simp only [lower,bind,Expr.bind]
    congr 1
    · exact lf (fun _ h => hc (List.mem_append_left _ h))
    · exact la (fun _ h => hc (List.mem_append_right _ h))

private theorem val_index (keys : List Key) (key : Key) (mem : key ∈ keys) (meaning : Key → Ty) :
    FiniteClients.prefixSub (keys.map meaning) (index keys key mem).val = meaning key := by
  let i : Fin keys.length := ⟨keys.idxOf key,List.idxOf_lt_length_iff.mpr mem⟩
  have got := FiniteClients.prefixSub_map_get meaning keys i
  simpa [index,i,List.get_eq_getElem,List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)] using got

private theorem slot_eval (keys : List Key) (key : Key) (mem : key ∈ keys)
    (meaning : Key → Ty) (v : Fin n → Ty) :
    (slot (n := n) keys key mem).eval (fun j => FiniteClients.prefixSub (keys.map meaning) j.val) v =
      meaning key := by
  unfold slot
  have general (j : Fin (arities keys).length) (k : Nat)
      (eq : (arities keys).get j = k) :
      (eq ▸ (Expr.op (n := n) j) : Expr (arities keys) n k).eval
        (fun i => FiniteClients.prefixSub (keys.map meaning) i.val) v =
        FiniteClients.prefixSub (keys.map meaning) j.val := by cases eq; rfl
  exact (general _ _ _).trans (val_index keys key mem meaning)

theorem Code.eval_lower (c : Code n k) (hc : c.names ⊆ keys) (meaning : Key → Ty) (v : Fin n → Ty) :
    (c.lower keys hc).eval (fun i => FiniteClients.prefixSub (keys.map meaning) i.val) v =
      c.eval meaning v := by
  induction c with
  | arg => rfl
  | name op j => exact slot_eval keys (op,j) _ meaning v
  | ap f a lf la =>
    simp only [lower,Expr.eval,eval]
    congr 1
    · exact lf (fun _ h => hc (List.mem_append_left _ h))
    · exact la (fun _ h => hc (List.mem_append_right _ h))

/-- Application order is de Bruijn order: the last slot is applied first. -/
def saturate : (k : Nat) → Code n k → (Fin k → Code n 0) → Code n 0
  | 0, f, _ => f
  | k+1, f, args => saturate k (.ap f (args (Fin.last k))) (fun i => args i.castSucc)

def node (op : Operation) (args : List (Code n 0)) : Code n 0 :=
  saturate args.length (.name op args.length) args.get

private theorem saturate_bind (k : Nat) (f : Code n k) (xs : Fin k → Code n 0)
    (v : Fin n → Code m 0) :
    (saturate k f xs).bind v = saturate k (f.bind v) (fun i => (xs i).bind v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _ _

theorem node_bind (op : Operation) (xs : List (Code n 0)) (v : Fin n → Code m 0) :
    (node op xs).bind v = node op (xs.map (fun x => x.bind v)) := by
  unfold node
  rw [saturate_bind]
  have changeLength (k l : Nat) (a : Fin k → Code m 0) (b : Fin l → Code m 0)
      (same : k = l) (points : ∀ i, a i = b (i.cast same)) :
      saturate k (.name op k) a = saturate l (.name op l) b := by
    subst l; have e := funext points; exact congrArg (saturate k (.name op k)) e
  apply changeLength _ _ _ _ (List.length_map ..).symm
  intro i; simp [List.get_eq_getElem]

private theorem apply_last (xs : List Ty) (f x : Ty) :
    GenericInterfaceSelectors.applyArgs f (xs ++ [x]) = GenericInterfaceSelectors.applyArgs (.app f x) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun t => Ty.app t a) ih

theorem saturate_eval (k : Nat) (f : Code n k) (xs : Fin k → Code n 0)
    (meaning : Key → Ty) (v : Fin n → Ty) :
    (saturate k f xs).eval meaning v = GenericInterfaceSelectors.applyVector (f.eval meaning v)
      (fun i => (xs i).eval meaning v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold GenericInterfaceSelectors.applyVector
    rw [List.ofFn_succ_last,apply_last]
    exact ih _ _

theorem node_eval (op : Operation) (xs : List (Code n 0)) (meaning : Key → Ty) (v : Fin n → Ty) :
    (node op xs).eval meaning v = GenericInterfaceSelectors.applyArgs (meaning (op,xs.length))
      (xs.map (fun c => c.eval meaning v)) := by
  rw [node,saturate_eval]
  unfold GenericInterfaceSelectors.applyVector
  congr 1
  change List.ofFn ((fun c : Code n 0 => c.eval meaning v) ∘ xs.get) = _
  rw [← List.map_ofFn,show List.ofFn xs.get = xs from List.ofFn_getElem]

private theorem saturate_good (k : Nat) (f : Code n k) (xs : Fin k → Code n 0)
    (P : Key → Prop) (head : ∀ c ∈ f.names, P c) (tails : ∀ i c, c ∈ (xs i).names → P c) :
    ∀ c ∈ (saturate k f xs).names, P c := by
  induction k with
  | zero => exact head
  | succ k ih =>
    apply ih _ _ (fun c m => (List.mem_append.mp m).elim (head c) (tails (Fin.last k) c))
    exact fun i => tails i.castSucc

theorem node_good (op : Operation) (xs : List (Code n 0))
    {P : Key → Prop} (here : P (op,xs.length)) (below : ∀ t ∈ xs, ∀ c ∈ t.names, P c) :
    ∀ c ∈ (node op xs).names, P c :=
  saturate_good _ _ _ P (by simpa [Code.names] using here)
    (fun i => below _ (List.get_mem _ i))

def needed (row : Fin 14 → Code 0 0) (g y : Code 2 0) : List Key :=
  (List.ofFn row).flatMap Code.names ++ (g.names ++ y.names)

/-- A finite supply of named operation trees yields precisely the finite
presentation required by the binary typing theorem. The four identities
are checked before attaching any Fω meaning to the names. -/
theorem from_codes {v : Fin 14 → Ty} (proper : ∀ i, HasKind outer (v i) .star)
    (row : Fin 14 → Code 0 0) (g y : Code 2 0) (meaning : Key → Ty)
    (kg : ∀ key ∈ needed row g y, HasKind outer (meaning key) (operationKind key.2))
    (back : ∀ i, Conv ((row i).eval meaning Fin.elim0) (v i))
    (ac : g.bind (BinaryRepresentations.inputs row 0 1) = y.bind (BinaryRepresentations.inputs row 4 5))
    (bd : g.bind (BinaryRepresentations.inputs row 2 3) = y.bind (BinaryRepresentations.inputs row 6 7))
    (px : g.bind (BinaryRepresentations.inputs row 8 9) = row 12)
    (qz : g.bind (BinaryRepresentations.inputs row 10 11) = row 13) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) (OpenObservations.quantify outer (BinaryRepresentations.body v)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify outer (BinaryRepresentations.body v)] (.var 0) t →
          F1.HasType d [p] (.var 0) t := by
  let keys := needed row g y
  have rc (i : Fin 14) : (row i).names ⊆ keys := fun _ h => List.mem_append_left _
    (List.mem_flatMap.mpr ⟨row i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩)
  have gc : g.names ⊆ keys := fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have yc : y.names ⊆ keys := fun _ h => List.mem_append_right _ (List.mem_append_right _ h)
  let low (i : Fin 14) := (row i).lower keys (rc i)
  have atPair (f : Code 2 0) (hc : f.names ⊆ keys) (i j : Fin 14) :
      ∃ h, (f.lower keys hc).bind (BinaryRepresentations.inputs low i j) =
        (f.bind (BinaryRepresentations.inputs row i j)).lower keys h := by
    have cov (s) : (BinaryRepresentations.inputs row i j s).names ⊆ keys := by
      unfold BinaryRepresentations.inputs; split <;> apply rc
    have actual := f.lower_bind (BinaryRepresentations.inputs row i j) hc cov
    refine ⟨f.names_bind _ hc cov,?_⟩
    rw [←actual]
    congr 1; funext s; simp only [BinaryRepresentations.inputs]; split <;> rfl
  have agree {a b : Code 0 0} {ha : a.names ⊆ keys} {hb : b.names ⊆ keys} (e : a = b) :
      a.lower keys ha = b.lower keys hb := by cases e; rfl
  have matchAt (i j k l : Fin 14) (e : g.bind (BinaryRepresentations.inputs row i j) =
      y.bind (BinaryRepresentations.inputs row k l)) :
      (g.lower keys gc).bind (BinaryRepresentations.inputs low i j) =
        (y.lower keys yc).bind (BinaryRepresentations.inputs low k l) := by
    obtain ⟨_,left⟩ := atPair g gc i j
    obtain ⟨_,right⟩ := atPair y yc k l
    exact left.trans ((agree e).trans right.symm)
  have resultAt (i j k : Fin 14) (e : g.bind (BinaryRepresentations.inputs row i j) = row k) :
      (g.lower keys gc).bind (BinaryRepresentations.inputs low i j) = low k := by
    obtain ⟨_,left⟩ := atPair g gc i j
    exact left.trans (agree e)
  have arguments (as : List Key) (valid : ∀ key ∈ as, HasKind outer (meaning key) (operationKind key.2)) :
      DomainHeads.Arguments outer (signature (arities as)) (as.map meaning) := by
    induction as with
    | nil => exact .nil
    | cons key more ih => exact .cons (valid _ (.head _)) (ih (fun i h => valid i (.tail _ h)))
  refine ⟨BinaryPresentation.declaration low,?_⟩
  apply BinaryPresentation.uniform proper low (g.lower keys gc) (y.lower keys yc)
    ⟨matchAt _ _ _ _ ac,matchAt _ _ _ _ bd,resultAt _ _ _ px,resultAt _ _ _ qz⟩ (arguments keys kg)
  intro i; rw [show low i = (row i).lower keys (rc i) from rfl,(row i).eval_lower]
  exact back i

end FrontierResearch.Lowering.OperationExpressions
