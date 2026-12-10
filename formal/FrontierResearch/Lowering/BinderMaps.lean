import FrontierResearch.Lowering.TerminalInputs
import FrontierResearch.Lowering.SimultaneousInputs

/-! Kind-correct weakening and simultaneous instantiation with two fixed
prefixes. All lists use the innermost variable first. -/
namespace FrontierResearch.Lowering.BinderMaps

open Problem5 Problem5.Omega ConversionCore ConversionNormal FiniteClients
open OpenObservations DomainHeads LocalSubstitution SimultaneousInputs

def liftRenN : Nat → (Nat → Nat) → Nat → Nat
  | 0, r => r
  | n+1, r => upRen (liftRenN n r)

/-- Insert fresh result variables between the argument variables and the
outer context. The argument variables keep their indices. -/
def shiftPast (as rs : List Kind) (b : Ty) : Ty :=
  b.rename (liftRenN as.length (fun j => rs.length + j))

/-- The direct identity declaration. First open the result prefix, then
instantiate the argument prefix at the chosen list of constructor values. -/
def resultBody (as rs : List Kind) (b : Ty) (vs : List Ty) : Ty :=
  .arr (quantify as b) (quantify rs ((shiftPast as rs b).subst (prefixSub vs)))

theorem lift_lookup (ks : List Kind) (env : ∀ {i k}, d[i]? = some k → e[r i]? = some k) :
    ∀ {i k}, (ks ++ d)[i]? = some k → (ks ++ e)[liftRenN ks.length r i]? = some k := by
  induction ks with
  | nil => exact env
  | cons q ks ih =>
    intro i k h
    cases i with
    | zero => exact h
    | succ j => exact ih h

private theorem shift_lookup (rs : List Kind) (h : d[i]? = some k) :
    (rs ++ d)[rs.length+i]? = some k := by
  induction rs with
  | nil => simpa using h
  | cons q rs ih => simpa only [List.length_cons, List.cons_append, Nat.succ_add, List.getElem?_cons_succ] using ih

theorem shiftPast_kind (kb : F1.HasKind (as ++ d) b k) :
    F1.HasKind (as ++ (rs ++ d)) (shiftPast as rs b) k :=
  F1.Boundary.kind_rename kb (lift_lookup as (fun h => shift_lookup rs h))

theorem shiftPast_omega (kb : HasKind (as ++ d) b k) :
    HasKind (as ++ (rs ++ d)) (shiftPast as rs b) k :=
  ProducersSyntax.omega_rename kb (lift_lookup as (fun h => shift_lookup rs h))

theorem first_append (l : F1.FirstContext a) (r : F1.FirstContext b) : F1.FirstContext (a ++ b) := by
  induction a with
  | nil => exact r
  | cons q a ih => exact ⟨l.1, ih l.2⟩

theorem quant_kind (first : F1.FirstContext ks) (kt : F1.HasKind (ks ++ d) t .star) :
    F1.HasKind d (quantify ks t) .star := by
  induction ks generalizing t with
  | nil => exact kt
  | cons k ks ih =>
    haveI : F1.FirstKind k := first.1
    exact ih first.2 (F1.HasKind.all kt)

theorem quant_omega (kt : HasKind (ks ++ d) t .star) : HasKind d (quantify ks t) .star := by
  induction ks generalizing t with
  | nil => exact kt
  | cons k ks ih => exact ih (HasKind.all kt)

theorem lift_validN (ks : List Kind) (v : Valid d e s) :
    Valid (ks ++ d) (ks ++ e) (liftSubN ks.length s) := by
  induction ks with
  | nil => exact v
  | cons q ks ih => exact lift_valid ih

theorem length_of_args (a : Arguments d ks xs) : xs.length = ks.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem args_map (a : Arguments d ks xs) (v : Valid d e s) :
    Arguments e ks (xs.map (fun x => x.subst s)) := by
  induction a with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (LocalKinding.kind_subst hx v) ih

theorem shift_eq (n : Nat) (t : Ty) : renameDepth n t = t.rename (fun j => n+j) := by
  induction n with
  | zero => simp only [renameDepth, Nat.zero_add]; exact (renameId t).symm
  | succ n ih =>
    change (renameDepth n t).rename Nat.succ = _
    rw [ih,tyRR]
    congr 1
    funext j
    simp [Nat.succ_add]

theorem quantify_rename (ks : List Kind) (b : Ty) (r : Nat → Nat) :
    (quantify ks b).rename r = quantify ks (b.rename (liftRenN ks.length r)) := by
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih => exact ih (.all k b)

theorem shifted_quantify (as rs : List Kind) (b : Ty) :
    renameDepth rs.length (quantify as b) = quantify as (shiftPast as rs b) := by
  rw [shift_eq,quantify_rename]
  rfl

private theorem lift_commute (n : Nat) (eq : ∀ i, v (r i) = (s i).rename p) :
    ∀ i, liftSubN n v (liftRenN n r i) = (liftSubN n s i).rename (liftRenN n p) := by
  induction n with
  | zero => exact eq
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      change ((liftSubN n v (liftRenN n r i)).rename Nat.succ) =
        (((liftSubN n s i).rename Nat.succ).rename (upRen (liftRenN n p)))
      rw [ih,tyRR,tyRR]
      rfl

theorem shift_subst (as rs : List Kind) (b : Ty) (s : Nat → Ty) :
    (shiftPast as rs b).subst (liftSubN as.length (liftSubN rs.length s)) =
      shiftPast as rs (b.subst (liftSubN as.length s)) := by
  unfold shiftPast
  rw [tySR,tyRS]
  apply congrArg (fun f => b.subst f)
  funext i
  apply lift_commute as.length _ i
  intro j
  rw [liftSubN_at,shift_eq]

private theorem prefix_comp (xs : List Ty) (s : Nat → Ty) : ∀ i,
    (prefixSub xs i).subst s = (liftSubN xs.length s i).subst (prefixSub (xs.map (fun x => x.subst s))) := by
  induction xs with
  | nil => exact fun i => (tyIdentity (s i)).symm
  | cons x xs ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      change (prefixSub xs i).subst s = ((liftSubN xs.length s i).rename Nat.succ).subst _
      rw [tySR]
      exact ih i

theorem subst_prefix (b : Ty) (xs : List Ty) (s : Nat → Ty) :
    (b.subst (prefixSub xs)).subst s =
      (b.subst (liftSubN xs.length s)).subst (prefixSub (xs.map (fun x => x.subst s))) := by
  rw [tySS,tySS]
  exact congrArg (fun f => b.subst f) (funext (prefix_comp xs s))

theorem result_sub (as rs : List Kind) (b : Ty) (vs : List Ty) (hlen : vs.length = as.length)
    (s : Nat → Ty) :
    (resultBody as rs b vs).subst s =
      resultBody as rs (b.subst (liftSubN as.length s)) (vs.map (fun x => x.subst (liftSubN rs.length s))) := by
  simp only [resultBody,Ty.subst,IdentityDomain.quantify_subst,subst_prefix,hlen,shift_subst]

end FrontierResearch.Lowering.BinderMaps
