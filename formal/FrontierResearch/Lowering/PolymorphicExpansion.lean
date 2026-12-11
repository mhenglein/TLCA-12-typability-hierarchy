import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.PointwiseCarrier
import FrontierResearch.Lowering.VariableSpine

/-! A single occurrence can be abstracted from a fully polymorphic typing.
Type generalization along the path is handled by quantifying the extracted
argument's declaration and reopening it at the original occurrence. -/
namespace FrontierResearch.Lowering.PolymorphicExpansion

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open LinearExpansion SubjectPreservation

private theorem well_cons (hk : F1.HasKind d t .star) (wf : WellFormed d g) :
    WellFormed d (t :: g) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hk
  · exact wf _ hu

private theorem well_shift (wf : WellFormed d g) (q : Kind) :
    WellFormed (q :: d) (g.map (Ty.rename Nat.succ)) := by
  intro u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact F1.Boundary.kind_rename (wf _ ha) (fun {_ _} look => by simpa using look)

private theorem well_insert (wf : WellFormed d g) (ha : F1.HasKind d a .star) (k : Nat) :
    WellFormed d (insertAt k a g) := by
  induction k generalizing g with
  | zero => exact well_cons ha wf
  | succ k ih =>
    cases g with
    | nil => exact wf
    | cons b g =>
      exact well_cons (wf _ (by simp))
        (ih (fun t ht => wf t (.tail _ ht)))

private theorem insert_map (f : Ty → Ty) (k) (a : Ty) (g : List Ty) :
    (insertAt k a g).map f = insertAt k (f a) (g.map f) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => cases g <;> simp [insertAt, ih]

private theorem other_lookup (i k : Nat) (g : List Ty) (a b : Ty) (ne : i ≠ k) :
    (insertAt k a g)[i]? = (insertAt k b g)[i]? := by
  induction k generalizing i g with
  | zero => cases i with | zero => exact (ne rfl).elim | succ i => rfl
  | succ k ih =>
    cases g with
    | nil => rfl
    | cons t g =>
      cases i with
      | zero => rfl
      | succ i => exact ih i g (fun eq => ne (congrArg Nat.succ eq))

/-- Pull a typing back through a term renaming. Only actual occurrences
must preserve their declarations. -/
private theorem unrename (ht : F1.HasType d g raw t) :
    ∀ (m : Term) (r : Nat → Nat) (out : List Ty), raw = rename r m →
    (∀ i, 0 < occurrences i m → ∀ {a}, g[r i]? = some a → out[i]? = some a) →
    F1.HasType d out m t := by
  induction ht with
  | var look hk =>
    intro m r out eq env
    cases m with
    | var i => cases eq; exact .var (env _ (by simp [occurrences]) look) hk
    | app | lam => cases eq
  | lam hk hb ih =>
    intro m r out eq env
    cases m with
    | var | app => cases eq
    | lam m =>
      cases eq
      apply F1.HasType.lam hk
      apply ih m (upRen r) _ rfl
      intro i use a look
      cases i with
      | zero => exact look
      | succ i => exact env i use look
  | app hf hu ihf ihu =>
    intro m r out eq env
    cases m with
    | var | lam => cases eq
    | app f u =>
      cases eq
      apply F1.HasType.app
      · exact ihf f r out rfl (fun i use => env i (by simp only [occurrences]; omega))
      · exact ihu u r out rfl (fun i use => env i (by simp only [occurrences]; omega))
  | gen _ ih =>
    intro m r out eq env
    apply F1.HasType.gen
    apply ih m r _ eq
    intro i use t look
    rw [List.getElem?_map] at look ⊢
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp look
    exact Option.map_eq_some_iff.mpr ⟨_,env i use ha,rfl⟩
  | inst _ hk ih => exact fun m r out eq env => .inst (ih m r out eq env) hk
  | conv _ cv hk ih => exact fun m r out eq env => .conv (ih m r out eq env) cv hk

/-- A term shifted past a fresh term binder can be typed without that binder. -/
theorem drop_head (h : F1.HasType d (a :: g) (rename Nat.succ m) t) :
    F1.HasType d g m t :=
  unrename h m Nat.succ g rfl (fun _ _ _ look => look)

/-- Reinsert a term declaration of any type at an unused index. -/
theorem unused (h : F1.HasType d g (subst (eraseSub k w) b) t)
    (no : occurrences k b = 0) (a : Ty) : F1.HasType d (insertAt k a g) b t := by
  rw [subst_unused _ _ _ no] at h
  apply unrename h b (eraseRen k) _ rfl
  intro i used t look
  exact insert_lookup look (fun e => by subst i; omega)

private theorem variable_case (h : F1.HasType d g m t) (once : occurrences k (.var i) = 1)
    (eq : m = subst (eraseSub k w) (.var i)) (bound : k ≤ g.length) :
    ∃ p, F1.HasType d (insertAt k p g) (.var i) t ∧ F1.HasType d g w p := by
  have eqi : i = k := by
    by_cases same : i = k
    · exact same
    · simp [occurrences, Ne.symm same] at once
  subst i
  have hw : F1.HasType d g w t := by simpa [eq, subst, eraseSub] using h
  exact ⟨t, .var (insert_self bound) (F1.Boundary.typing_is_proper hw), hw⟩

private theorem rebind_under_gen [F1.FirstKind q] (wf : WellFormed d g)
    (bound : k ≤ g.length) (hp : F1.HasKind (q :: d) p .star)
    (h : F1.HasType (q :: d) (insertAt k p (g.map (Ty.rename Nat.succ))) b t) :
    F1.HasType (q :: d) ((insertAt k (.all q p) g).map (Ty.rename Nat.succ)) b t := by
  rw [insert_map]
  have well := well_insert (well_shift wf q) hp k
  have bound' : k ≤ (g.map (Ty.rename Nat.succ)).length := by simpa using bound
  have env : TypedSub (q :: d) (insertAt k p (g.map (Ty.rename Nat.succ)))
      (insertAt k ((Ty.all q p).rename Nat.succ) (g.map (Ty.rename Nat.succ))) Term.var := by
    intro i a look
    by_cases atHole : i = k
    · subst i
      rw [insert_self bound'] at look
      cases look
      have hAll : F1.HasKind (q :: d) ((Ty.all q p).rename Nat.succ) .star :=
        F1.Boundary.kind_rename (F1.HasKind.all hp)
          (fun {_ _} look => by simpa using look)
      have entry := F1.HasType.var (insert_self (k := k) bound') hAll
      have inst := F1.HasType.inst entry (F1.HasKind.var (i := 0) (d := q :: d) (by rfl))
      rw [PointwiseCarrier.instantiate_fresh] at inst
      exact inst
    · exact .var ((other_lookup i k _ p _ atHole) ▸ look)
        (well _ (List.mem_of_getElem? look))
  have result := typing_subst h well env
  have eid := (VariableSpine.subst_vars b id).trans (rename_id b)
  exact eid ▸ result

private theorem abstract_once (h : F1.HasType d g m t) :
    ∀ (b w : Term) (k : Nat), m = subst (eraseSub k w) b →
    occurrences k b = 1 → k ≤ g.length → WellFormed d g →
    ∃ p, F1.HasType d (insertAt k p g) b t ∧ F1.HasType d g w p := by
  induction h with
  | var look hk =>
    intro b w k eq once bound _
    cases b with
    | var i => exact variable_case (.var look hk) once eq bound
    | lam | app => cases eq
  | @lam d dom g m cod hk h ih =>
    intro b w k eq once bound wf
    cases b with
    | var i => exact variable_case (.lam hk h) once eq bound
    | app => cases eq
    | lam b =>
      cases eq
      have e : subst (lift (eraseSub k w)) b =
          subst (eraseSub (k+1) (rename Nat.succ w)) b := by rw [eraseSub_lift]
      obtain ⟨p, body, arg⟩ := ih b (rename Nat.succ w) (k+1) e once
        (by simp; omega) (well_cons hk wf)
      exact ⟨p, .lam hk body, drop_head arg⟩
  | @app d g f dom cod u hf hu ihf ihu =>
    intro b w k eq once bound wf
    cases b with
    | var i => exact variable_case (.app hf hu) once eq bound
    | lam => cases eq
    | app left right =>
      cases eq
      change occurrences k left + occurrences k right = 1 at once
      by_cases single : occurrences k left = 1
      · obtain ⟨p,l,arg⟩ := ihf left w k rfl single bound wf
        exact ⟨p,.app l (unused hu (by omega) p),arg⟩
      · obtain ⟨p,r,arg⟩ := ihu right w k rfl (by omega) bound wf
        exact ⟨p,.app (unused hf (by omega) p) r,arg⟩
  | @gen q d m t g fq h ih =>
    intro b w k eq once bound wf
    obtain ⟨p, body, arg⟩ := ih b w k eq once (by simpa using bound) (well_shift wf q)
    exact ⟨.all q p, .gen (rebind_under_gen wf bound (F1.Boundary.typing_is_proper arg) body),
      .gen arg⟩
  | inst h hk ih =>
    intro b w k eq once bound wf
    obtain ⟨p,body,arg⟩ := ih b w k eq once bound wf
    exact ⟨p,.inst body hk,arg⟩
  | conv h cv hk ih =>
    intro b w k eq once bound wf
    obtain ⟨p,body,arg⟩ := ih b w k eq once bound wf
    exact ⟨p,.conv body cv hk,arg⟩

/-- Expand a single-use beta contraction at an arbitrary impredicative
F₁ type. The surrounding term and kind contexts may be open. -/
theorem linear_beta (once : occurrences 0 b = 1) (h : F1.HasType d g (Subject.inst b u) t)
    (wf : WellFormed d g) : F1.HasType d g (.app (.lam b) u) t := by
  obtain ⟨p, body, arg⟩ := abstract_once h b u 0 (by rw [eraseSub_zero]; rfl) once
    (Nat.zero_le _) wf
  exact .app (.lam (F1.Boundary.typing_is_proper arg) body) arg

/-- Every typing of the reduct can be restored in the same well-kinded context. -/
def Restores (original reduct : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → F1.HasType d g reduct t → F1.HasType d g original t

private def SameChildren : Term → Term → Prop
  | .var i, .var j => i = j
  | .lam a, .lam b => Restores a b
  | .app f u, .app g v => Restores f g ∧ Restores u v
  | _, _ => False

private theorem rebuild (h : F1.HasType d g n t) :
    ∀ m, SameChildren m n → WellFormed d g → F1.HasType d g m t := by
  induction h with
  | var look hk =>
    intro m rel wf
    cases m with
    | var i => cases rel; exact .var look hk
    | lam | app => exact False.elim rel
  | lam hk body _ =>
    intro m rel wf
    cases m with
    | lam b => exact .lam hk (rel (well_cons hk wf) body)
    | var | app => exact False.elim rel
  | app hf hu _ _ =>
    intro m rel wf
    cases m with
    | app f u => exact .app (rel.1 wf hf) (rel.2 wf hu)
    | var | lam => exact False.elim rel
  | gen h ih => exact fun m rel wf => .gen (ih m rel (well_shift wf _))
  | inst h hk ih => exact fun m rel wf => .inst (ih m rel wf) hk
  | conv h cv hk ih => exact fun m rel wf => .conv (ih m rel wf) cv hk

theorem Restores.lam (h : Restores m n) : Restores (.lam m) (.lam n) :=
  fun wf typed => rebuild typed _ h wf

theorem Restores.left (h : Restores m n) : Restores (.app m u) (.app n u) :=
  fun wf typed => rebuild typed _ ⟨h, fun _ self => self⟩ wf

theorem Restores.right (h : Restores m n) : Restores (.app f m) (.app f n) :=
  fun wf typed => rebuild typed _ ⟨fun _ self => self, h⟩ wf

private theorem restores_step (e : LinearStep m n) : Restores m n := by
  induction e with
  | beta b u once => exact fun wf h => linear_beta once h wf
  | lam _ ih => exact ih.lam
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

/-- The contracted redex may occur beneath lambdas, in operands, or in
function position under any of the implicit type rules. -/
theorem reverse_step (e : LinearStep m n) (h : F1.HasType d g n t) (wf : WellFormed d g) :
    F1.HasType d g m t := restores_step e wf h

theorem reverse_steps (path : LinearSteps m n) (h : F1.HasType d g n t) (wf : WellFormed d g) :
    F1.HasType d g m t := by
  induction path with
  | refl => exact h
  | cons e more ih => exact reverse_step e (ih h) wf

end FrontierResearch.Lowering.PolymorphicExpansion
