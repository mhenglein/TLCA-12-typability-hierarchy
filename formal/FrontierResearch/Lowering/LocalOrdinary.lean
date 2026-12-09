import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.LocalTrace

/-! Substituting a first-order constructor in a normal Fω body can expose
applications of an abstraction only at a proper argument. Normalize both
children first. One such contraction then already has a normal result. -/
namespace FrontierResearch.Lowering.LocalOrdinary

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open LocalKinding LocalProjection LocalSubstitution LocalTrace

private structure Result (d : List Kind) (t : Ty) (k : Kind) (u : Ty) : Prop where
  kind : HasKind d u k
  normal : BetaNormal u
  source : Conv t u
  projected : Conv (raw d t) (raw d u)

private abbrev Heads (d : List Kind) (s : Nat → Ty) :=
  ∀ {i j}, d[i]? = some j → BetaNormal (s i) ∧ (¬ F1.FirstKind j → NotAbs (s i))

private theorem lift_heads {d : List Kind} {s : Nat → Ty} (v : Heads d s) :
    Heads (q :: d) (liftSub s) := by
  intro i j hi
  cases i with
  | zero => exact ⟨.var, fun _ _ _ h => by cases h⟩
  | succ i => exact ⟨normalRename (v hi).1 _, fun ne => notAbs_rename _ ((v hi).2 ne) _⟩

private theorem first_parts {j k : Kind} (h : F1.FirstKind (.arr j k)) :
    j = .star ∧ F1.FirstKind k := by
  cases j with
  | star => exact ⟨rfl, ⟨h.ok⟩⟩
  | arr => cases h.ok

private theorem abs_or_neutral (t : Ty) : (∃ j b, t = .abs j b) ∨ NotAbs t := by
  cases t with
  | abs j b => exact .inl ⟨j,b,rfl⟩
  | var | arr | all | app => exact .inr (fun _ _ h => by cases h)

private theorem apply_normal (hf : HasKind e f (.arr j k))
    (fn : Result e f (.arr j k) nf) (arg : Result e a j na)
    (head : ¬ F1.FirstKind (.arr j k) → NotAbs nf) :
    ∃ u, Result e (.app f a) k u ∧ (¬ F1.FirstKind k → NotAbs u) := by
  rcases abs_or_neutral nf with ⟨r, b, rfl⟩ | neutral
  · have first : F1.FirstKind (.arr j k) := by
      by_cases ok : F1.firstKind (.arr j k) = true
      · exact ⟨ok⟩
      · exact False.elim (head (fun h => ok h.ok) _ _ rfl)
    obtain ⟨rfl, cod⟩ := first_parts first
    have eq : r = .star := by have h := fn.kind; cases h; rfl
    subst r
    have bk : HasKind (.star :: e) b k := by have h := fn.kind; cases h; assumption
    have bn : BetaNormal b := by have h := fn.normal; cases h; assumption
    refine ⟨instantiate b na, ⟨kind_inst bk arg.kind, proper_inst_normal bk bn arg.normal,
      (Conv.app fn.source arg.source).trans .beta, ?_⟩, fun no => False.elim (no cod)⟩
    rw [raw_inst bk arg.kind]
    simp only [raw, ProducersReadback.infer_iff.mpr hf]
    exact (Conv.app fn.projected arg.projected).trans (Conv.beta (k := .star))
  · refine ⟨.app nf na, ⟨.app fn.kind arg.kind, .app fn.normal arg.normal neutral,
      .app fn.source arg.source, ?_⟩, fun _ _ _ eq => by cases eq⟩
    cases j with
    | star =>
      simp only [raw, ProducersReadback.infer_iff.mpr hf, ProducersReadback.infer_iff.mpr fn.kind]
      exact .app fn.projected arg.projected
    | arr =>
      simp only [raw, ProducersReadback.infer_iff.mpr hf, ProducersReadback.infer_iff.mpr fn.kind]
      exact fn.projected

private theorem normalize_subst (hn : BetaNormal t) (hk : HasKind d t k)
    (v : Valid d e s) (heads : Heads d s) :
    ∃ u, Result e (t.subst s) k u ∧ (¬ F1.FirstKind k → NotAbs t → NotAbs u) := by
  induction hn generalizing d e k s with
  | var =>
    cases hk with
    | var hi => exact ⟨_, ⟨v hi, (heads hi).1, .refl, .refl⟩, fun no _ => (heads hi).2 no⟩
  | arr _ _ i₁ i₂ =>
    cases hk with
    | arr ha hb =>
      obtain ⟨a, x, _⟩ := i₁ ha v heads
      obtain ⟨b, y, _⟩ := i₂ hb v heads
      exact ⟨.arr a b, ⟨.arr x.kind y.kind, .arr x.normal y.normal, .arr x.source y.source,
        .arr x.projected y.projected⟩, fun _ _ _ _ eq => by cases eq⟩
  | all _ ih =>
    cases hk with
    | all hb =>
      obtain ⟨b, x, _⟩ := ih hb (lift_valid v) (lift_heads heads)
      exact ⟨.all _ b, ⟨.all x.kind, .all x.normal, .all x.source, .all x.projected⟩,
        fun _ _ _ _ eq => by cases eq⟩
  | @abs _ j _ ih =>
    cases hk with
    | abs hb =>
      obtain ⟨b, x, _⟩ := ih hb (lift_valid v) (lift_heads heads)
      refine ⟨.abs j b, ⟨.abs x.kind, .abs x.normal, .abs x.source, ?_⟩,
        fun _ nf => False.elim (nf _ _ rfl)⟩
      cases j with
      | star => exact .abs x.projected
      | arr => exact LocalKinding.inst_congr x.projected .refl
  | app _ _ nonabs ih ia =>
    cases hk with
    | app hf ha =>
      obtain ⟨nf, x, support⟩ := ih hf v heads
      obtain ⟨na, y, _⟩ := ia ha v heads
      obtain ⟨u, z, nz⟩ := apply_normal (kind_subst hf v) x y (fun no => support no nonabs)
      exact ⟨u, z, fun no _ => nz no⟩

/-- The whole body and argument may contain genuine high quantifiers. Only
the kind of the variable being replaced is restricted. -/
theorem first_project_inst (first : F1.FirstKind q) (hb : HasKind (q :: d) b k) (ha : HasKind d a q) :
    Conv (instantiate (project hb) (project ha)) (project (kind_inst hb ha)) := by
  let nb := key hb
  let na := key ha
  have heads : Heads (q :: d) (FiniteClients.oneSub na.val) := by
    intro i j hi
    cases i with
    | zero => exact ⟨na.property.1, fun no => False.elim (no ((Option.some.inj hi : q = j) ▸ first))⟩
    | succ i => exact ⟨.var, fun _ _ _ eq => by cases eq⟩
  obtain ⟨u, r, _⟩ := normalize_subst nb.property.1 (key_kind hb) (single_valid (key_kind ha)) heads
  have toNormal : Conv (instantiate b a) u :=
    (LocalKinding.inst_congr nb.property.2 na.property.2).trans r.source
  unfold project
  rw [key_of_normal _ r.normal toNormal, ← raw_inst (key_kind hb) (key_kind ha)]
  exact r.projected

theorem first_kind_step (first : F1.FirstKind q) (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) :
    stepOK hb ha = true := (stepOK_iff hb ha).mpr (.inr (first_project_inst first hb ha))

end FrontierResearch.Lowering.LocalOrdinary
