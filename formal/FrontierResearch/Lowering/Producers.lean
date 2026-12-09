import FrontierResearch.Lowering.ProducersSyntax

/-! A Curry term derivation can form, pass, return and eliminate a new finite
scheme under live term assumptions. Only source kinds and source constructor
conversions constrain the choice of a high instance. The component code can
itself be a scheme whose target type differs from its source type. -/
namespace FrontierResearch.Lowering.Producers

open Problem5 Problem5.Omega
open ProducersSyntax
open FiniteClients (renameDepth prefixSub oneSub)

/-- One source choice supplies every observation of this binder. Its output
annotations must agree in Fω. They are recursively translated in F₁. -/
structure Instance (w : List Binder) (b : Binder) where
  fn : Ty
  kind : HasKind (kinds .source w) fn b.kind
  output : Fin b.count → Code w
  agrees : ∀ i, Conv ((b.atColumn i).apply fn) ((output i).realize .source)

/-- Ordinary impredicative instantiation can take any coded proper type. -/
def ordinary (a : Code w) : Instance w scalar :=
  ⟨a.realize .source, a.kinding.1, fun _ => a, fun _ => .refl⟩

/-- A checkable instance of the older output test is also an instance of the
structural rule. It fills each column with its closed first-order normal form. -/
def from_normal_forms (b : Binder) (hf : HasKind [] f b.kind)
    (ok : ∀ i, Representability.canRepresent ((b.atColumn i).kinding hf) = true) :
    Instance w b where
  fn := f
  kind := omega_closed hf
  output i := .fixed (ConversionKeys.key ((b.atColumn i).kinding hf)).val
    (by simpa only [Representability.canRepresent, decide_eq_true_eq, Representability.infer_iff] using ok i)
  agrees i := by
    change Conv _ (ConversionKeys.key ((b.atColumn i).kinding hf)).val
    exact (ConversionKeys.key ((b.atColumn i).kinding hf)).property.2

/-- Conversion of closed first-order leaves, with congruence at the same
annotated binder. An arbitrary source path between closed leaves is permitted. -/
inductive Equiv : {w : List Binder} → Code w → Code w → Prop where
  | refl (a : Code w) : Equiv a a
  | symm : Equiv a b → Equiv b a
  | trans : Equiv a b → Equiv b c → Equiv a c
  | fixed : Conv a b → Equiv (.fixed a ka) (.fixed b kb)
  | arr : Equiv a A → Equiv b B → Equiv (.arr a b) (.arr A B)
  | all {w} {b : Binder} {a A : Code (b :: w)} : Equiv a A → Equiv (.all b a) (.all b A)

private theorem Equiv.converts (h : Equiv a b) (s : Side) :
    Conv (a.realize s) (b.realize s) := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact ih.sym
  | trans _ _ ih ij => exact ih.trans ij
  | fixed eq => exact eq
  | arr _ _ ia ib => exact .arr ia ib
  | @all _ b _ _ _ ih => exact wrap_conv b s ih

/-- These rules never ask for an F₁ term judgment. A fresh source constructor
is absent from the old term context: gen weakens every old declaration. -/
inductive Deriv : {w : List Binder} → List (Code w) → Term → Code w → Prop where
  | var : ctx[i]? = some a → Deriv ctx (.var i) a
  | lam : Deriv (a :: ctx) m b → Deriv ctx (.lam m) (.arr a b)
  | app : Deriv ctx f (.arr a b) → Deriv ctx m a → Deriv ctx (.app f m) b
  | gen {w} {ctx : List (Code w)} {b : Binder} {m : Term} {a : Code (b :: w)} :
      Deriv (ctx.map (Code.rename (Column.there (b := b)))) m a →
      Deriv ctx m (.all b a)
  | inst {w} {ctx : List (Code w)} {b : Binder} {a : Code (b :: w)} {m : Term} :
      Deriv ctx m (.all b a) → (i : Instance w b) →
      Deriv (w := w) ctx m (a.substitute (assign i.output))
  /-- A closed F₁ leaf can itself be a universal. Its raw eliminator keeps
  the result as a closed leaf, available to the rest of the derivation. -/
  | instFixed {w} {ctx : List (Code w)} {m : Term} {k : Kind} {b u : Ty}
      (hk : F1.HasKind [] (.all k b) .star) (hu : F1.HasKind [] u k) :
      Deriv ctx m (.fixed (.all k b) hk) →
      Deriv ctx m (.fixed (instantiate b u) (by cases hk with | all hb => exact F1.Boundary.kind_instantiate hb hu))
  | conv : Deriv ctx m a → Equiv a b → Deriv ctx m b

private theorem generalize_many (n : Nat)
    (h : F1.HasType (List.replicate n .star ++ d) (g.map (renameDepth n)) m t) :
    F1.HasType d g m (Finite.closeSlots n t) := by
  induction n generalizing t with
  | zero => simpa [renameDepth, Finite.closeSlots] using h
  | succ n ih =>
    apply ih
    apply F1.HasType.gen
    simpa [List.replicate_succ, List.map_map, Function.comp_def, renameDepth] using h

/-- Substituting an instance in a structural source type agrees with the
original Fω constructor instantiation, even beneath nested quantifiers. -/
theorem Instance.source_subst (i : Instance w b) (a : Code (b :: w)) :
    Conv (instantiate (a.realize .source) i.fn)
      ((a.substitute (assign i.output)).realize .source) := by
  apply realize_substitute a .source (assign i.output) (oneSub i.fn)
  intro col
  cases col with
  | here j =>
    change Conv (((b.atColumn j).apply (.var 0)).subst (oneSub i.fn)) _
    rw [Observation.apply_subst]
    exact i.agrees j
  | there j =>
    have same : oneSub i.fn = prefixSub [i.fn] := by funext n; cases n <;> rfl
    change Conv ((renameDepth [i.fn].length (j.realize .source)).subst (oneSub i.fn)) (j.realize .source)
    rw [same, undo_prefix]
    exact .refl

private theorem source_step (i : Instance w b) (a : Code (b :: w))
    (h : HasType (kinds .source w) ctx m ((Code.all b a).realize .source)) :
    HasType (kinds .source w) ctx m ((a.substitute (assign i.output)).realize .source) := by
  exact HasType.conv (HasType.inst h i.kind) (i.source_subst a) (a.substitute (assign i.output)).kinding.1

private theorem target_step (i : Instance w b) (a : Code (b :: w))
    (h : F1.HasType (kinds .target w) ctx m ((Code.all b a).realize .target)) :
    F1.HasType (kinds .target w) ctx m ((a.substitute (assign i.output)).realize .target) := by
  let args := List.ofFn (fun j => (i.output j).realize .target)
  have proper : ∀ x ∈ args, F1.HasKind (kinds .target w) x .star := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact (i.output j).kinding.2
  have inst := FiniteClients.closeSlots_inst h args (by simp [args]) proper
  have eq : Conv ((a.realize .target).subst (prefixSub args))
      ((a.substitute (assign i.output)).realize .target) := by
    apply realize_substitute
    intro col
    cases col with
    | here j =>
      change Conv (prefixSub args j.val) ((i.output j).realize .target)
      rw [show prefixSub args j.val = _ from first_prefix (fun z => (i.output z).realize .target) j]
      exact .refl
    | there j =>
      change Conv ((renameDepth b.count (j.realize .target)).subst (prefixSub args)) (j.realize .target)
      have cancel := undo_prefix (j.realize .target) args
      rw [show args.length = b.count by simp [args]] at cancel
      rw [cancel]
      exact .refl
  have hk := (a.substitute (assign i.output)).kinding.2
  exact .conv inst (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper inst) hk eq) hk

/-- The same subject, including open subjects, receives both actual typings.
Each occurrence of a variable reads one declaration in the corresponding
context. Producers and consumers may be nested to any finite depth. -/
theorem Deriv.both (h : Deriv (w := w) g m a) :
    HasType (kinds .source w) (g.map (Code.realize .source)) m (a.realize .source) ∧
    F1.HasType (kinds .target w) (g.map (Code.realize .target)) m (a.realize .target) := by
  induction h with
  | @var w g i a look =>
    exact ⟨.var (by simp [List.getElem?_map, look]) a.kinding.1,
           .var (by simp [List.getElem?_map, look]) a.kinding.2⟩
  | @lam _ a _ _ _ _ ih => exact ⟨.lam a.kinding.1 ih.1, .lam a.kinding.2 ih.2⟩
  | app _ _ iF iM => exact ⟨.app iF.1 iM.1, .app iF.2 iM.2⟩
  | @gen w ctx b m a _ ih =>
    constructor
    · apply HasType.gen
      simpa only [List.map_map, Function.comp_def, realize_weaken, Binder.width, renameDepth, kinds] using ih.1
    · apply generalize_many
      simpa only [List.map_map, Function.comp_def, realize_weaken, Binder.width, kinds] using ih.2
  | inst _ i ih => exact ⟨source_step i _ ih.1, target_step i _ ih.2⟩
  | instFixed _ hu _ ih =>
    exact ⟨.inst ih.1 (omega_closed (F1.Embedding.hasKind_embed hu)), .inst ih.2 (Shared.closed_kind hu)⟩
  | conv _ eq ih =>
    exact ⟨.conv ih.1 (eq.converts .source) (Code.kinding _).1,
           .conv ih.2 (ConversionReflection.reflect_conv (Code.kinding _).2 (Code.kinding _).2
             (eq.converts .target)) (Code.kinding _).2⟩

private theorem first_world (w : List Binder) : F1.FirstContext (kinds .target w) := by
  induction w with
  | nil => trivial
  | cons b w ih =>
    change F1.FirstContext (List.replicate b.count .star ++ kinds .target w)
    generalize b.count = n
    induction n with
    | zero => exact ih
    | succ n hn =>
      simpa only [List.replicate_succ, List.cons_append, F1.FirstContext] using
        (And.intro F1.firstKind_star hn)

theorem same_term (h : Deriv (w := w) g m a) : F1.Typable m := by
  refine ⟨kinds .target w, g.map (Code.realize .target), a.realize .target, first_world w, ?_, h.both.2⟩
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  exact t.kinding.2

end FrontierResearch.Lowering.Producers
