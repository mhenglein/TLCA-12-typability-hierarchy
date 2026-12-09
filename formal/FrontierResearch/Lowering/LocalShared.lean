import FrontierResearch.Lowering.LocalColumns

/-! Different source declarations may carry different finite observation
lists. Every marked lookup uses its full shared scheme before it is
instantiated. Its distinct uses may choose arbitrary high constructors. -/
namespace FrontierResearch.Lowering.LocalShared

open Problem5 Problem5.Omega OmegaTrace LocalKinding LocalProjection LocalTrace
open FiniteClients
open ProducersSyntax (omega_rename)

/-- A finite high declaration, specified wholly by its source inputs and body. -/
structure Spec where
  inputs : List Ty
  kind : ∀ i, F1.HasKind [] (inputs.get i) Finite.unaryKind
  body : Finite.SlotExpr inputs

def Spec.source (z : Spec) := highScheme z.inputs z.body
def Spec.target (z : Spec) := lowScheme z.inputs z.body

theorem Spec.source_kind (z : Spec) : HasKind d z.source .star := by
  apply ProducersSyntax.omega_closed
  exact .all (Finite.omega_kind z.inputs (Finite.of_closed_kinding z.kind).1 0 z.body)

theorem Spec.target_kind (z : Spec) : F1.HasKind d z.target .star := by
  apply Shared.closed_kind
  apply closeSlots_kind
  simpa using Finite.first_kind z.inputs (Finite.of_closed_kinding z.kind).2.1 0 z.body

abbrev Marks := List (Option Spec)

/-- An ordinary entry uses its canonical projection. Each marked entry uses
its own complete list of columns once for all occurrences. -/
inductive Layout (d : List Kind) : List Ty → List Ty → Marks → Prop where
  | nil : Layout d [] [] []
  | ordinary (h : HasKind d a .star) : Layout d g e tags →
      Layout d (a :: g) (project h :: e) (none :: tags)
  | scheme (z : Spec) : Layout d g e tags →
      Layout d (z.source :: g) (z.target :: e) (some z :: tags)

private theorem ordinary_lookup {i : Nat} (env : Layout d g e tags) (hk : HasKind d a .star)
    (look : g[i]? = some a) (tag : tags[i]? = some none) : e[i]? = some (project hk) := by
  induction env generalizing i with
  | nil => simp at look
  | ordinary ha _ ih => cases i with
    | zero => cases Option.some.inj look; rfl
    | succ => exact ih look tag
  | scheme _ _ ih => cases i with
    | zero => cases tag
    | succ => exact ih look tag

private theorem scheme_lookup {i : Nat} (env : Layout d g e tags) (tag : tags[i]? = some (some z)) :
    e[i]? = some z.target := by
  induction env generalizing i with
  | nil => simp at tag
  | ordinary _ _ ih => cases i with
    | zero => cases tag
    | succ => exact ih tag
  | scheme w _ ih => cases i with
    | zero => cases Option.some.inj (Option.some.inj tag); rfl
    | succ => exact ih tag

private theorem shift_layout (env : Layout d g e tags) (q : Kind) :
    Layout (q :: d) (g.map (Ty.rename Nat.succ)) (e.map (Ty.rename Nat.succ)) tags := by
  induction env with
  | nil => exact .nil
  | ordinary h _ ih =>
    simp only [List.map_cons]
    rw [← project_rename h (e := q :: d) (r := Nat.succ) (fun {_ _} hv => hv)]
    exact .ordinary _ ih
  | scheme z _ ih =>
    have src : z.source.rename Nat.succ = z.source := by
      rw [← ConversionNormal.substVarRename]
      exact Shared.closed_omega_sub (z.source_kind (d := [])) _
    have tgt : z.target.rename Nat.succ = z.target := by
      rw [← ConversionNormal.substVarRename]
      exact Shared.closed_sub (z.target_kind (d := [])) _
    simp only [List.map_cons, src, tgt]
    exact .scheme z ih

/-- A marked variable must be instantiated when read. The surrounding proof
uses the ordinary six raw rules, with the local test at other eliminations. -/
inductive Uses : {d : List Kind} → {g : List Ty} → {m : Term} → {a : Ty} →
    Marks → Trace d g m a → Prop where
  | var {i : Nat} {g : List Ty} {tags : Marks} (look : g[i]? = some a)
      (hk : HasKind d a .star) (tag : tags[i]? = some none) : Uses tags (.var look hk)
  | lam (hk : HasKind d a .star) {v : Trace d (a :: g) m b} :
      Uses (none :: tags) v → Uses tags (.lam hk v)
  | app {f : Trace d g m (.arr a b)} {x : Trace d g n a} :
      Uses tags f → Uses tags x → Uses tags (.app f x)
  | gen {g : List Ty} {t : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b} :
      Uses tags t → Uses tags (.gen t)
  | inst {t : Trace d g m (.all q b)} (ha : HasKind d a q) :
      Uses tags t → stepOK (unAll (proper t.typing)) ha = true → Uses tags (.inst t ha)
  | conv {t : Trace d g m a} (c : Conv a b) (hb : HasKind d b .star) :
      Uses tags t → Uses tags (.conv t c hb)
  | use {i : Nat} {g : List Ty} {tags : Marks} (z : Spec) (tag : tags[i]? = some (some z))
      (look : g[i]? = some z.source) (hf : HasKind d f Finite.highKind) :
      Uses tags (.inst (.var look z.source_kind) hf)

theorem lower (t : Trace d g m a) (ok : Uses tags t) (env : Layout d g e tags) :
    F1.HasType (d.map cut) e m (project (proper t.typing)) := by
  induction ok generalizing e with
  | var look hk tag => exact .var (ordinary_lookup env hk look tag) (project_kind hk)
  | @lam _ _ _ _ _ _ hk v _ ih =>
    rw [project_arr hk (proper v.typing)]
    exact .lam (project_kind hk) (ih (.ordinary hk env))
  | @app _ _ _ _ _ _ _ f x _ _ ih ix =>
    have funType := ih env
    rw [project_arr (left (proper f.typing)) (right (proper f.typing))] at funType
    exact .app funType (ix env)
  | @gen _ _ _ _ _ _ t _ ih =>
    rw [project_all (proper t.typing)]
    exact .gen (ih (shift_layout env _))
  | @inst _ _ _ _ _ _ _ t ha _ step ih =>
    let hb := unAll (proper t.typing)
    have fn := ih env
    rw [project_all hb] at fn
    exact lower_step hb ha step fn
  | @conv _ _ _ _ _ _ t eq hb _ ih =>
    rw [← project_conv (proper t.typing) hb eq]
    exact ih env
  | use z tag look hf =>
    exact LocalColumns.eliminate z.body hf (fun i => F1.Embedding.hasKind_embed (z.kind i))
      (.var look z.source_kind) (.var (scheme_lookup env tag) z.target_kind)

theorem close_one (z : Spec) (t : Trace d [z.source] m a) (ok : Uses [some z] t) :
    HasType d [] (.lam m) (.arr z.source a) ∧
      F1.HasType (d.map cut) [] (.lam m) (.arr z.target (project (proper t.typing))) :=
  ⟨.lam z.source_kind t.typing, .lam z.target_kind (lower t ok (.scheme z .nil))⟩

end FrontierResearch.Lowering.LocalShared
