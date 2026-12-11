import FrontierResearch.Lowering.BinaryNormalRows

/-! Evaluating a type function on proper inputs can be compared at any finite
arity by opening it once at fresh variables. The two functions being compared
may even have different arities. -/
namespace FrontierResearch.Lowering.ProperInputs
open Problem5 Problem5.Omega FiniteClients GenericInterfaceSelectors ArrowObservationAlgebra

theorem apply_map_congr (xs : List α) (a b : α → Ty) (f : Ty)
    (h : ∀ x ∈ xs, Conv (a x) (b x)) :
    Conv (applyArgs f (xs.map a)) (applyArgs f (xs.map b)) := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih => exact .app (ih (fun y hy => h y (.tail _ hy))) (h x (.head _))

theorem apply_vector_congr (f : Ty) (a b : Fin n → Ty) (h : ∀ i, Conv (a i) (b i)) :
    Conv (applyVector f a) (applyVector f b) := by
  simpa [List.map_ofFn,applyVector,Function.comp_def] using
    apply_map_congr (List.ofFn (id : Fin n → Fin n)) a b f (fun i _ => h i)

private theorem tail (xs : List Ty) (i : Nat) : prefixSub xs (xs.length + i) = .var i := by
  induction xs with
  | nil => simp [prefixSub]
  | cons t xs ih => simpa [prefixSub,Nat.succ_add] using ih

private theorem input_kind {i : Nat} (h : i < n)
    (hj : (List.replicate n Kind.star ++ ctx)[i]? = some j) : j = .star := by
  simpa [List.getElem?_append,h] using hj.symm

theorem valid (a : Fin n → Ty) (ha : ∀ i, HasKind ctx (a i) .star) :
    LocalSubstitution.Valid (List.replicate n .star ++ ctx) ctx (prefixSub (List.ofFn a)) := by
  intro i j hj
  by_cases h : i < n
  · have hk := input_kind h hj
    subst j
    simpa only [ProducersSyntax.first_prefix a ⟨i,h⟩] using ha ⟨i,h⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [show prefixSub (List.ofFn a) (n+i) = Ty.var i by simpa using tail (List.ofFn a) i]
    exact .var (by simpa [List.getElem?_append] using hj)

def fill (t : Value (List.replicate n .star ++ ctx)) (a : Fin n → Value ctx) : Value ctx where
  raw := t.raw.subst (prefixSub (List.ofFn (fun i => (a i).raw)))
  kind := LocalKinding.kind_subst t.kind (valid _ (fun i => (a i).kind))
  normal := by
    apply LocalSubstitution.normal_sub t.normal t.kind
    intro i j hj
    by_cases h : i < n
    · rw [show prefixSub (List.ofFn (fun i => (a i).raw)) i = (a ⟨i,h⟩).raw from
        ProducersSyntax.first_prefix _ ⟨i,h⟩]
      exact ⟨(a ⟨i,h⟩).normal,fun ne => False.elim (ne (input_kind h hj))⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [show prefixSub (List.ofFn (fun i => (a i).raw)) (n+i) = Ty.var i by
        simpa using tail (List.ofFn (fun i => (a i).raw)) i]
      exact ⟨.var,fun _ _ _ eq => by cases eq⟩

/-- The same normalized open body is used at every argument vector. -/
def probe (n : Nat) (f : Ty) := applyVector (renameDepth n f) (fun i : Fin n => .var i.val)

theorem probe_kind (hf : HasKind ctx f (arrows n .star)) :
    HasKind (List.replicate n .star ++ ctx) (probe n f) .star := by
  apply StateTransition.vector_kind (StateTransition.lift_kind hf n)
  intro i
  exact .var (by simp [List.getElem?_append,i.isLt])

private theorem probe_sub (f : Ty) (a : Fin n → Ty) :
    (probe n f).subst (prefixSub (List.ofFn a)) = applyVector f a := by
  rw [probe,StateTransition.vector_sub]
  have head := ProducersSyntax.undo_prefix f (List.ofFn a)
  rw [List.length_ofFn] at head
  rw [head]
  congr 1
  exact funext (ProducersSyntax.first_prefix a)

theorem evaluate (hf : HasKind ctx f (arrows n .star)) {a : Fin n → Ty}
    (ha : ∀ i, HasKind ctx (a i) .star) :
    Conv (applyVector f a) (fill (ofKind (probe_kind hf)) (fun i => ofKind (ha i))).raw := by
  have step := Rigid.raw_sub (toNormal (probe_kind hf))
    (prefixSub (List.ofFn (fun i => (ofKind (ha i)).raw)))
  rw [probe_sub] at step
  exact (apply_vector_congr f _ _ (fun i => toNormal (ha i))).trans step

theorem value_ext {a b : Value ctx} (h : a.raw = b.raw) : a = b := by
  cases a; cases b; cases h; rfl

theorem fill_eq_normal (hf : HasKind ctx f (arrows n .star)) {a : Fin n → Ty}
    (ha : ∀ i, HasKind ctx (a i) .star) :
    fill (ofKind (probe_kind hf)) (fun i => ofKind (ha i)) =
      ofKind (StateTransition.vector_kind hf ha) := by
  apply value_ext
  exact ObserverPairs.same_normal (fill _ _).normal (ofKind _).normal
    ((evaluate hf ha).sym.trans (toNormal (StateTransition.vector_kind hf ha)))

/-- Conversion of outputs is exactly equality of the filled normal trees. -/
theorem equal_iff (hf : HasKind ctx f (arrows n .star)) (hg : HasKind ctx g (arrows m .star))
    {a : Fin n → Ty} {b : Fin m → Ty} (ha : ∀ i, HasKind ctx (a i) .star)
    (hb : ∀ i, HasKind ctx (b i) .star) :
    Conv (applyVector f a) (applyVector g b) ↔
      (fill (ofKind (probe_kind hf)) (fun i => ofKind (ha i))).raw =
        (fill (ofKind (probe_kind hg)) (fun i => ofKind (hb i))).raw := by
  have l := evaluate hf ha
  have r := evaluate hg hb
  exact ⟨fun cv => ObserverPairs.same_normal (fill _ _).normal (fill _ _).normal
    (l.sym.trans (cv.trans r)),fun eq => l.trans (eq ▸ r.sym)⟩

end FrontierResearch.Lowering.ProperInputs
