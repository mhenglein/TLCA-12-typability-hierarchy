import FrontierResearch.Lowering.FamilyContexts
import FrontierResearch.Lowering.DomainHeads

/-! A shared declaration can keep a fixed local head and choose a caller's
proper inputs inside that head, even when every caller has a different result. -/
namespace FrontierResearch.Lowering.BoundHeadFamilies

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients GenericInterfaceSelectors OpenObservations QuantifiedClients
open FamilyContexts DomainHeads LookupHeads

/-- Number of arguments of the leftmost constructor in an application. -/
def width : Ty → Nat
  | .app f _ => width f + 1
  | _ => 0

private inductive Shape (j : Nat) : Nat → Ty → Prop where
  | var : Shape j 0 (.var j)
  | app : Shape j n f → Shape j (n+1) (.app f x)

private theorem shape_sub (sp : HeadSpine d j h k b) (s : Nat → Ty) (keep : s j = .var j) :
    Shape j (width b) (b.subst s) := by
  induction sp with
  | var => simpa [Ty.subst, keep, width] using (Shape.var (j := j))
  | applied _ _ ih => exact .app ih

private theorem shape_par (sp : Shape j n f) (step : Par f t) : Shape j n t := by
  induction sp generalizing t with
  | var => cases step; exact .var
  | app funShape ih =>
    cases step with
    | app sf _ => exact .app (ih sf)
    | beta => cases funShape

private theorem shape_star (sp : Shape j n f) (steps : Star f t) : Shape j n t := by
  induction steps with
  | refl => exact sp
  | tail _ step ih => exact shape_par ih step

private theorem read_shape (sp : Shape j n t) (kt : F1.HasKind d t k) :
    d[j]? = some (arrows n k) ∧ ∃ xs : List Ty, xs.length = n ∧
      applyArgs (.var j) xs = t ∧ ∀ x ∈ xs, F1.HasKind d x .star := by
  induction sp generalizing k with
  | var =>
    cases kt with | var h => exact ⟨h, [], rfl, rfl, by simp⟩
  | @app n f a sp ih =>
    cases kt with
    | app kf ka =>
      obtain ⟨head, xs, size, body, allArgs⟩ := ih kf
      exact ⟨head, a :: xs, by simp [size], congrArg (fun z => Ty.app z a) body, by
        intro x mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ka
        · exact allArgs x tail⟩

/-- An actual first-order representative of a specialized headed body has
the same variable and arity. Its arguments can be read as proper F₁ types. -/
theorem recover (sp : HeadSpine es j h k b) (s : Nat → Ty) (keep : s j = .var j)
    (kt : F1.HasKind d t k) (cv : Conv (b.subst s) t) :
    d[j]? = some (arrows (width b) k) ∧ ∃ v : Fin (width b) → Ty,
      (∀ i, F1.HasKind d (v i) .star) ∧ Conv (applyVector (.var j) v) t := by
  let nf := ConversionKeys.key (F1.Embedding.hasKind_embed kt)
  obtain ⟨z, steps, fromNormal⟩ := convJoin (cv.trans nf.property.2)
  obtain rfl := normalStarEq nf.property.1 fromNormal
  have kind : F1.HasKind d nf.val k := (F1.conv_wellKinded (ConversionReflection.key_in_f1 kt)).2
  obtain ⟨head, xs, size, same, allArgs⟩ := read_shape (shape_star (shape_sub sp s keep) steps) kind
  let v (i : Fin (width b)) := xs.get (i.cast size.symm)
  have list : List.ofFn v = xs := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hj
      simp [v]
  refine ⟨head, v, fun i => allArgs _ (List.get_mem xs _), ?_⟩
  unfold applyVector
  rw [list,same]
  exact nf.property.2.sym

private theorem quant_kind (first : F1.FirstContext ks) (kt : F1.HasKind (ks ++ d) t .star) :
    F1.HasKind d (quantify ks t) .star := by
  induction ks generalizing t with
  | nil => exact kt
  | cons k ks ih =>
    haveI : F1.FirstKind k := first.1
    exact ih first.2 (F1.HasKind.all kt)

private theorem vector_conv {v w : Fin n → Ty} (h : ∀ i, Conv (v i) (w i)) :
    Conv (applyVector f v) (applyVector f w) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    simp only [applyVector,List.ofFn_succ,applyArgs]
    exact .app (ih (fun i => h i.succ)) (h 0)

private theorem vector_spine (xs : List Ty) (base : HeadSpine d j head (arrows xs.length k) f)
    (args : ∀ x ∈ xs, F1.HasKind d x .star) : HeadSpine d j head k (applyArgs f xs) := by
  induction xs generalizing k with
  | nil => exact base
  | cons x xs ih => exact (ih base (fun y hy => args y (.tail _ hy))).app (args x (.head _))

private theorem head_kind (look : ks[j]? = some (arrows m .star)) (v : Fin m → Ty)
    (kv : ∀ i, F1.HasKind (ks ++ d) (v i) .star) :
    F1.HasKind (ks ++ d) (applyVector (.var j) v) .star := by
  have lj : j < ks.length := (List.getElem?_eq_some_iff.mp look).1
  have h : (ks ++ d)[j]? = some (arrows m .star) := by rwa [List.getElem?_append_left lj]
  apply apply_kind (args := List.ofFn v) (k := .star) (by simpa using (F1.HasKind.var h))
  intro x mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact kv i

/-- All callers keep the same bound head in the argument. Its proper
arguments and the entire codomain may vary from one caller to another. -/
theorem join_rows {ds : Fin n → List Kind} (ks : List Kind) (first : F1.FirstContext ks)
    (look : ks[j]? = some (arrows m .star))
    (v : ∀ _ : Fin n, Fin m → Ty) (r : Fin n → Ty) (ctx : ∀ i, F1.FirstContext (ds i))
    (kv : ∀ i l, F1.HasKind (ks ++ ds i) (v i l) .star)
    (kr : ∀ i, F1.HasKind (ds i) (r i) .star) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0)
      (quantify (ds i) (.arr (quantify ks (applyVector (.var j) (v i))) (r i))) := by
  obtain ⟨big, low, blocks⟩ := common_blocks ds ctx
  let block i := Classical.choice (blocks i)
  let args (l : Fin m) := combined ks block (fun i => v i l)
  let res := combined [] block r
  have allArgs l : F1.HasKind (ks ++ arrows n .star :: big) (args l) .star :=
    combined_kind ks block _ (fun i => kv i l)
  have body := head_kind look args allArgs
  have domain := quant_kind first body
  have result := combined_kind [] block r kr
  let joint := Ty.arr (quantify ks (applyVector (.var j) args)) res
  have hj : j < ks.length := (List.getElem?_eq_some_iff.mp look).1
  have bound : BoundHead ks (arrows n .star :: big) (applyVector (.var j) args) := by
    refine ⟨j,arrows m .star,hj, vector_spine (List.ofFn args) ?_ ?_⟩
    · rw [List.length_ofFn]
      apply HeadSpine.var
      simpa [List.getElem?_append_left hj] using look
    · intro x mem
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp mem
      exact allArgs l
  have prod : F1.HasType (arrows n .star :: big) [] Term.identity joint :=
    .lam domain (first_lookup_any ⟨inferInstance,low⟩ domain (F1.Embedding.hasKind_embed body)
      .refl bound result)
  apply close_family ctx low block prod
  · intro i
    exact F1.HasKind.arr (quant_kind first (head_kind look (v i) (kv i))) (kr i)
  · intro i
    change Conv (.arr _ _) (.arr _ _)
    apply Conv.arr _ (combined_select [] block r kr i)
    rw [IdentityDomain.quantify_subst,StateTransition.vector_sub]
    apply quantify_conv ks
    change Conv (applyVector (liftSubN ks.length _ j) _) _
    rw [ProducersSyntax.lift_local _ hj]
    exact vector_conv (fun l => combined_select ks block _ (fun a => kv a l) i)

end FrontierResearch.Lowering.BoundHeadFamilies
