import FrontierResearch.Lowering.PointwiseSource

/-! With one external observation, quantification over observers has the
same instances, for typing a term, as quantification over proper types.
This uses implicit type operations, so there is no eta expansion of terms. -/
namespace FrontierResearch.Lowering.SingleObservation

open Problem5 Problem5.Omega ConversionCore ConversionNormal LocalKinding
open ProducersSyntax (omega_rename)

/-- Change the innermost parameter while keeping every outer binder fixed. -/
private def replace (x : Ty) : Nat → Ty
  | 0 => x
  | i+1 => .var (i+1)

def observe (g : Ty) : Ty := .app (.var 0) (g.rename Nat.succ)

def high (k : Kind) (g e : Ty) : Ty := .all (.arr k .star) (e.subst (replace (observe g)))

private theorem observe_kind (hg : HasKind d g k) :
    HasKind (Kind.arr k .star :: d) (observe g) .star :=
  .app (.var rfl) (omega_rename hg (r := Nat.succ) (fun {_ _} look => look))

private theorem under (hx : HasKind (j :: d) x .star) :
    LocalSubstitution.Valid (.star :: d) (j :: d) (replace x) := by
  intro i k look
  cases i with
  | zero => cases look; exact hx
  | succ i => exact .var (i := i+1) look

theorem high_kind (hg : HasKind d g k) (he : HasKind (.star :: d) e .star) :
    HasKind d (high k g e) .star :=
  .all (kind_subst he (under (observe_kind hg)))

private theorem reopen (b x : Ty) :
    instantiate (b.rename (upRen Nat.succ)) x = b.subst (replace x) := by
  unfold instantiate
  rw [tySR]
  apply congrArg (fun f => b.subst f)
  funext i
  cases i <;> rfl

private theorem subst_congr (b : Ty) (s t : Nat → Ty) (cv : ∀ i, Conv (s i) (t i)) :
    Conv (b.subst s) (b.subst t) := by
  have lift {s t : Nat → Ty} (cc : ∀ i, Conv (s i) (t i)) :
      ∀ i, Conv (liftSub s i) (liftSub t i) := by
    intro i
    cases i with
    | zero => exact .refl
    | succ i => exact convRename (cc i) Nat.succ
  induction b generalizing s t with
  | var i => exact cv i
  | arr _ _ l r => exact .arr (l _ _ cv) (r _ _ cv)
  | all _ _ ih => exact .all (ih _ _ (lift cv))
  | abs _ _ ih => exact .abs (ih _ _ (lift cv))
  | app _ _ l r => exact .app (l _ _ cv) (r _ _ cv)

private theorem constant_evaluation (k : Kind) (g e : Ty) :
    Conv ((e.subst (replace (observe g))).subst (replace (.abs k (.var 1)))) e := by
  rw [tySS]
  conv => rhs; rw [← tyIdentity e]
  apply subst_congr
  intro i
  cases i with
  | zero => exact .beta
  | succ i => exact .refl

/-- The term, term context, and ambient kind context are identical in the two
judgments. E may have arbitrary internal types and binders and use its
proper parameter any number of times. G can be open and of any kind. -/
theorem typing_iff (hg : HasKind d g k) (he : HasKind (.star :: d) e .star) :
    HasType d ctx m (high k g e) ↔ HasType d ctx m (.all .star e) := by
  constructor
  · intro h
    apply HasType.gen
    have c : HasKind (.star :: d) (.abs k (.var 1)) (.arr k .star) := .abs (.var rfl)
    have use := HasType.inst (PointwiseSource.under_binder h .star) c
    change HasType _ _ _ (instantiate ((e.subst (replace (observe g))).rename (upRen Nat.succ)) _) at use
    rw [reopen] at use
    exact .conv use (constant_evaluation k g e) he
  · intro h
    apply HasType.gen
    have use := HasType.inst (PointwiseSource.under_binder h (.arr k .star)) (observe_kind hg)
    change HasType _ _ _ (instantiate (e.rename (upRen Nat.succ)) _) at use
    exact reopen e (observe g) ▸ use

private theorem high_rename (k : Kind) (g e : Ty) (r : Nat → Nat) :
    (high k g e).rename r = high k (g.rename r) (e.rename (upRen r)) := by
  unfold high
  simp only [Ty.rename, tyRS, tySR]
  congr 2
  funext i
  cases i with
  | zero => simp only [replace, observe, Ty.rename, tyRR]; rfl
  | succ i => rfl

/-- Either orientation can be used at a lookup. -/
private inductive Exchange (d : List Kind) : Ty → Ty → Prop where
  | same (t) : Exchange d t t
  | observed (hg : HasKind d g k) (he : HasKind (.star :: d) e .star) :
      Exchange d (high k g e) (.all .star e)
  | proper (hg : HasKind d g k) (he : HasKind (.star :: d) e .star) :
      Exchange d (.all .star e) (high k g e)

private theorem Exchange.use (h : Exchange d actual expected) (look : env[i]? = some actual)
    (hk : HasKind d expected .star) : HasType d env (.var i) expected := by
  cases h with
  | same _ => exact .var look hk
  | observed hg he => exact (typing_iff hg he).1 (.var look (high_kind hg he))
  | proper hg he => exact (typing_iff hg he).2 (.var look (.all he))

private theorem shifted_family (he : HasKind (.star :: d) e .star) (q : Kind) :
    HasKind (.star :: q :: d) (e.rename (upRen Nat.succ)) .star := by
  apply omega_rename he
  intro i k look
  cases i with
  | zero => exact look
  | succ i => exact look

private theorem Exchange.shift (h : Exchange d a b) (q : Kind) :
    Exchange (q :: d) (a.rename Nat.succ) (b.rename Nat.succ) := by
  cases h with
  | same a => exact .same _
  | observed hg he =>
    rw [high_rename]
    exact .observed (omega_rename hg (fun {_ _} look => look)) (shifted_family he q)
  | proper hg he =>
    rw [high_rename]
    exact .proper (omega_rename hg (fun {_ _} look => look)) (shifted_family he q)

private abbrev ContextExchange d (before after : List Ty) :=
  ∀ {i : Nat} {a : Ty}, before[i]? = some a → ∃ b, after[i]? = some b ∧ Exchange d b a

/-- Rebuild a typing when a relation on declarations survives fresh kind
binders and can be realized at each term-variable lookup. -/
private theorem retype_lookups {R : List Kind → Ty → Ty → Prop} (same : ∀ d t, R d t t)
    (use : ∀ {d a b} {g : List Ty} {i : Nat}, R d a b → g[i]? = some a →
      HasKind d b .star → HasType d g (.var i) b)
    (shift : ∀ {d a b}, R d a b → ∀ q, R (q :: d) (a.rename Nat.succ) (b.rename Nat.succ))
    (h : HasType d ctx m a)
    (env : ∀ {i : Nat} {t : Ty}, ctx[i]? = some t → ∃ u, out[i]? = some u ∧ R d u t) :
    HasType d out m a := by
  induction h generalizing out with
  | var look hk => obtain ⟨_, here, relation⟩ := env look; exact use relation here hk
  | lam hk _ ih =>
    apply HasType.lam hk
    apply ih
    intro i t look
    cases i with
    | zero => cases look; exact ⟨_, rfl, same _ _⟩
    | succ i => exact env look
  | app _ _ f u => exact .app (f env) (u env)
  | @gen q _ _ _ _ _ ih =>
    apply HasType.gen
    apply ih
    intro i a look
    rw [List.getElem?_map] at look
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp look
    obtain ⟨b, hb, step⟩ := env ht
    exact ⟨b.rename Nat.succ, Finite.map_getElem? _ hb, shift step q⟩
  | inst _ hk ih => exact .inst (ih env) hk
  | conv _ cv hk ih => exact .conv (ih env) cv hk

private theorem retype (h : HasType d ctx m a) (env : ContextExchange d ctx out) :
    HasType d out m a :=
  retype_lookups (R := Exchange) (fun _ t => .same t) Exchange.use Exchange.shift h env

/-- A replacement at a single assumption works throughout an arbitrary
body if its lookup can recover the old declaration in every kind context.
Both declarations here are invariant under weakening by a new kind binder. -/
theorem replace_closed_assumption (original replacement : Ty)
    (ho : original.rename Nat.succ = original) (hr : replacement.rename Nat.succ = replacement)
    (lookup : ∀ {d : List Kind} {g : List Ty} {i : Nat}, g[i]? = some replacement →
      HasType d g (.var i) original)
    (h : HasType d (original :: ctx) m a) : HasType d (replacement :: ctx) m a := by
  let rel := fun (_ : List Kind) (u t : Ty) => u = t ∨ (u = replacement ∧ t = original)
  refine retype_lookups (R := rel) (fun _ _ => Or.inl rfl) ?_ ?_ h ?_
  · intro d u t g i edge hit hk
    rcases edge with same | ⟨rfl, rfl⟩
    · exact .var (same ▸ hit) hk
    · exact lookup hit
  · intro d u t edge q
    rcases edge with rfl | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hr, ho⟩
  · intro i t hit
    cases i with
    | zero =>
      cases hit
      exact ⟨_, rfl, Or.inr ⟨rfl, rfl⟩⟩
    | succ i => exact ⟨_, hit, Or.inl rfl⟩

private theorem exchange_head (ex : Exchange d b a) :
    ContextExchange d (a :: ctx) (b :: ctx) := by
  intro i v look
  cases i with
  | zero => cases look; exact ⟨_, rfl, ex⟩
  | succ i => exact ⟨_, look, .same _⟩

/-- A supplied argument may be looked up, applied, returned, or specialized
anywhere in an arbitrary source proof. Its declaration can be changed in
either direction while preserving the body, all other assumptions and the
result type. -/
theorem assumption_iff (hg : HasKind d g k) (he : HasKind (.star :: d) e .star) :
    HasType d (high k g e :: ctx) m b ↔ HasType d (.all .star e :: ctx) m b :=
  ⟨fun h => retype h (exchange_head (.proper hg he)), fun h => retype h (exchange_head (.observed hg he))⟩

/-- Eliminate or restore the single observed quantifier on both sides of a
function body. The body can make arbitrary implicit type choices internally. -/
theorem body_iff (hg : HasKind d g k) (hi : HasKind (.star :: d) i .star)
    (hv : HasKind d v j) (ho : HasKind (.star :: d) o .star) :
    HasType d (high k g i :: ctx) m (high j v o) ↔
      HasType d (.all .star i :: ctx) m (.all .star o) :=
  (assumption_iff hg hi).trans (typing_iff hv ho)

end FrontierResearch.Lowering.SingleObservation
