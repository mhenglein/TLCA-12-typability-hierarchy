import FrontierResearch.Lowering.TransportColumns

/-! Reconstruct target judgments directly from the six rules of a raw Fω
tree. Function domains, results and variable occurrences all use the same
translation of the original source type. -/
namespace FrontierResearch.Lowering.TransportTrace

open Problem5 Problem5.Omega OmegaTrace LocalKinding LocalProjection LocalTrace
open LocalShared TransportShape ConversionKeys
open ProducersReadback (infer infer_iff)
open ProducersSyntax (omega_rename)

/-- A type introduction may replay its subject under several fresh variables.
The executable checker is fixed for the whole proof. -/
structure Introduction where
  check : List Kind → List Ty → Term → Spec → Bool
  sound : ∀ {d g m z}, check d g m z = true → F1.HasType d g m z.target

def entry (R : Reader) (d : List Kind) (a : Ty) : Ty :=
  if h : infer d a = some .star then translate R (infer_iff.mp h) else Rigid.unitTy

theorem entry_eq (R : Reader) (ha : HasKind d a .star) : entry R d a = translate R ha := by
  simp [entry, infer_iff.mpr ha]

def context (R : Reader) (d : List Kind) (g : List Ty) := g.map (entry R d)

private theorem context_shift (R : Reader) (q : Kind) (hg : ∀ a ∈ g, HasKind d a .star) :
    context R (q :: d) (g.map (Ty.rename Nat.succ)) = (context R d g).map (Ty.rename Nat.succ) := by
  simp only [context, List.map_map]
  apply List.map_congr_left
  intro a mem
  have ha := hg a mem
  have hs := omega_rename (r := Nat.succ) (e := q :: d) ha (fun {_ _} hv => hv)
  exact (entry_eq R hs).trans ((translate_rename R ha (r := Nat.succ) (l := Nat.pred) (e := q :: d)
    (fun {_ _} hv => hv) (fun _ => rfl)).trans (congrArg (Ty.rename Nat.succ) (entry_eq R ha).symm))

private theorem ctx_shift_kind {g : List Ty} (q : Kind) (hg : ∀ a ∈ g, HasKind d a .star) :
    ∀ a ∈ g.map (Ty.rename Nat.succ), HasKind (q :: d) a .star := by
  intro a h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact omega_rename (hg x hx) (fun {_ _} hv => hv)

private theorem witness_kind (R : Reader) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) :
    F1.HasKind (d.map cut) (instantiate (translate R hb) (translate R ha)) .star :=
  F1.Boundary.kind_instantiate (translate_kind R hb) (translate_kind R ha)

/-- For a universal that keeps a single target binder, try all literal
witnesses and the translated source argument up to constructor conversion. -/
def ordinary (R : Reader) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) : Bool :=
  (LocalMatch.pick (d.map cut) q (translate R hb) (translate R (kind_inst hb ha))).isSome ||
    (key (F1.Embedding.hasKind_embed (witness_kind R hb ha))).val ==
    (key (F1.Embedding.hasKind_embed (translate_kind R (kind_inst hb ha)))).val

theorem ordinary_iff (R : Reader) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) :
    ordinary R hb ha = true ↔
      (∃ w, F1.HasKind (d.map cut) w (cut q) ∧ instantiate (translate R hb) w = translate R (kind_inst hb ha)) ∨
      Conv (instantiate (translate R hb) (translate R ha)) (translate R (kind_inst hb ha)) := by
  simp only [ordinary, Bool.or_eq_true, LocalMatch.pick_iff, beq_iff_eq, key_eq_iff]

private theorem ordinary_lower (R : Reader) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q)
    (valid : ordinary R hb ha = true) (h : F1.HasType (d.map cut) e m (.all (cut q) (translate R hb))) :
    F1.HasType (d.map cut) e m (translate R (kind_inst hb ha)) := by
  rcases (ordinary_iff R hb ha).mp valid with ⟨_, hw, eq⟩ | eq
  · exact eq ▸ F1.HasType.inst h hw
  · exact .conv (.inst h (translate_kind R ha))
      (ConversionReflection.reflect_conv (witness_kind R hb ha) (translate_kind R (kind_inst hb ha)) eq)
      (translate_kind R (kind_inst hb ha))

def accepts (R : Reader) (I : Introduction) : {d : List Kind} → {g : List Ty} → {m : Term} →
    {a : Ty} → Trace d g m a → Bool
  | _, _, _, _, .var _ _ => true
  | _, _, _, _, .lam _ t => accepts R I t
  | _, _, _, _, .app f u => accepts R I f && accepts R I u
  | d, g, m, _, @Trace.gen q _ _ _ _ t =>
    let hb := proper t.typing
    match atBinder R hb with
    | none => accepts R I t
    | some z => I.check (d.map cut) (context R d g) m z ||
        (z.target == .all (cut q) (translate R hb) && accepts R I t)
  | _, _, _, _, .inst t ha =>
    let hb := unAll (proper t.typing)
    accepts R I t && ((atBinder R hb).isSome || ordinary R hb ha)
  | _, _, _, _, .conv t _ _ => accepts R I t

theorem lower (R : Reader) (I : Introduction) (t : Trace d g m a)
    (ok : accepts R I t = true) (hg : ∀ b ∈ g, HasKind d b .star) :
    F1.HasType (d.map cut) (context R d g) m (translate R (proper t.typing)) := by
  induction t with
  | var look hk =>
    apply F1.HasType.var _ (translate_kind R hk)
    simp only [context, List.getElem?_map, look, Option.map_some, entry_eq R hk]
  | @lam d a g m b ha t ih =>
    rw [translate_arr R ha (proper t.typing)]
    apply F1.HasType.lam (translate_kind R ha)
    have ctx : context R d (a :: g) = translate R ha :: context R d g := by simp only [context, List.map_cons, entry_eq R ha]
    rw [← ctx]
    apply ih ok
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ha
    · exact hg _ h
  | app f u ihf ihu =>
    obtain ⟨ofn, oarg⟩ := Bool.and_eq_true_iff.mp ok
    have fn := ihf ofn hg
    rw [translate_arr R (left (proper f.typing)) (right (proper f.typing))] at fn
    exact .app fn (ihu oarg hg)
  | @gen q d m b g t ih =>
    let hb := proper t.typing
    have fallback (v : accepts R I t = true) :
        F1.HasType (d.map cut) (context R d g) m (.all (cut q) (translate R hb)) := by
      apply F1.HasType.gen
      rw [← context_shift R q hg]
      exact ih v (ctx_shift_kind q hg)
    rw [translate_all R hb]
    cases h : atBinder R hb with
    | none => exact fallback (by simpa only [accepts, h] using ok)
    | some z =>
      change (match atBinder R hb with
        | none => accepts R I t
        | some z => I.check _ _ _ z || (z.target == .all (cut q) (translate R hb) && accepts R I t)) = true at ok
      rw [h] at ok
      rcases Bool.or_eq_true_iff.mp ok with hIntro | hSingle
      · exact I.sound hIntro
      · obtain ⟨eq, hChild⟩ := Bool.and_eq_true_iff.mp hSingle
        exact (eq_of_beq eq).symm ▸ fallback hChild
  | inst t ha ih =>
    let hb := unAll (proper t.typing)
    obtain ⟨child, hStep⟩ := Bool.and_eq_true_iff.mp ok
    have fn := ih child hg
    rw [translate_all R hb] at fn
    cases found : atBinder R hb with
    | none =>
      rw [found] at fn
      exact ordinary_lower R hb ha (by simpa only [found, Option.isSome_none, Bool.false_or] using hStep) fn
    | some z =>
      rw [found] at fn
      exact TransportColumns.eliminate R hb ha found fn
  | conv t eq hb ih =>
    rw [← translate_conv R (proper t.typing) hb eq]
    exact ih ok hg

theorem typable (R : Reader) (I : Introduction) (t : Trace d g m a)
    (ok : accepts R I t = true) (hg : ∀ b ∈ g, HasKind d b .star) : F1.Typable m := by
  have first (xs : List Kind) : F1.FirstContext (xs.map cut) := by
    induction xs with
    | nil => trivial
    | cons k _ ih => exact ⟨cutFirst k, ih⟩
  refine ⟨d.map cut, context R d g, _, first _, ?_, lower R I t ok hg⟩
  intro b h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  rw [entry_eq R (hg x hx)]
  exact translate_kind R (hg x hx)

end FrontierResearch.Lowering.TransportTrace
