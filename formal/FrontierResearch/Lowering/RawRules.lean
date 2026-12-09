import FrontierResearch.Lowering.ProducersReadback

/-! A bounded raw-rule control for issue #21.

The closed F₁ leaf

    `∀X:★.∀g:★→★.g X → g X`

is recoverable as one fixed code leaf.  After eliminating `X` at a closed
proper type, the remaining scheme has a visible unary observation and is
recoverable structurally.  This separates successful local recovery from the
shape of the premise code used by a rule-by-rule reconstruction.
-/
namespace FrontierResearch.Lowering.RawRules

open Problem5 Problem5.Omega
open ProducersSyntax ProducersReadback Producers

def closedLeaf : Ty :=
  .all .star (.all Rigid.unary
    (.arr (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))))

theorem closedLeaf_kind : F1.HasKind [] closedLeaf .star := by
  exact .all (.all (.arr (.app (.var rfl) (.var rfl))
    (.app (.var rfl) (.var rfl))))

def properArgument : Ty := Rigid.unitTy

theorem properArgument_kind : F1.HasKind [] properArgument .star := by
  exact .all (.arr (.var rfl) (.var rfl))

theorem properArgument_omega_kind : HasKind [] properArgument .star :=
  F1.Embedding.hasKind_embed properArgument_kind

def afterProper : Ty :=
  .all Rigid.unary
    (.arr (.app (.var 0) properArgument) (.app (.var 0) properArgument))

theorem afterProper_kind : F1.HasKind [] afterProper .star := by
  exact .all (.arr (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))))
    (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))))

theorem closedLeaf_omega_kind : HasKind [] closedLeaf .star :=
  F1.Embedding.hasKind_embed closedLeaf_kind

theorem afterProper_omega_kind : HasKind [] afterProper .star :=
  F1.Embedding.hasKind_embed afterProper_kind

theorem closedLeaf_instantiate :
    instantiate (.all Rigid.unary
      (.arr (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))))
      properArgument = afterProper := by
  rfl

def closedLeafCode : Code [] := .fixed closedLeaf closedLeaf_kind

def afterProperBinder : Binder :=
  ⟨Rigid.unary, 1, fun _ => .arg properArgument
    (F1.Embedding.hasKind_embed properArgument_kind) .done⟩

def afterProperCode : Code [] :=
  .all afterProperBinder
    (.arr (.var (.here ⟨0, by simp [afterProperBinder]⟩))
      (.var (.here ⟨0, by simp [afterProperBinder]⟩)))

theorem closedLeaf_normal : ConversionNormal.BetaNormal closedLeaf := by
  have leaf : ConversionNormal.BetaNormal (.app (.var 0) (.var 1)) :=
    .app .var .var (by intro k b h; cases h)
  exact .all (.all (.arr leaf leaf))

theorem afterProper_normal : ConversionNormal.BetaNormal afterProper := by
  have leaf : ConversionNormal.BetaNormal
      (.app (.var 0) properArgument) :=
    .app .var (.all (.arr .var .var)) (by intro k b h; cases h)
  exact .all (.arr leaf leaf)

theorem properArgument_normal : ConversionNormal.BetaNormal properArgument := by
  exact .all (.arr .var .var)

theorem afterProper_not_unit :
    ¬ F1.Conv [] .star afterProper Rigid.unitTy := by
  intro h
  obtain ⟨w, left, right⟩ := ConversionCore.convJoin
    (F1.Embedding.conv_embed h)
  have leftEq : w = afterProper :=
    ConversionNormal.normalStarEq afterProper_normal left
  have rightEq : w = Rigid.unitTy :=
    ConversionNormal.normalStarEq properArgument_normal right
  exact (by decide : afterProper ≠ Rigid.unitTy) (leftEq.symm.trans rightEq)

theorem closedLeaf_code_source : closedLeafCode.realize .source = closedLeaf := by
  rfl

theorem closedLeaf_code_target : closedLeafCode.realize .target = closedLeaf := by
  rfl

theorem afterProper_code_source : afterProperCode.realize .source = afterProper := by
  rfl

theorem afterProper_code_target : afterProperCode.realize .target = Rigid.unitTy := by
  rfl

theorem closedLeaf_recover :
    (recover [] closedLeaf_omega_kind).map Subtype.val = some closedLeafCode := by
  rw [recover_from_normal [] closedLeaf_omega_kind closedLeaf_normal .refl]
  rfl

theorem closedLeaf_recover_target :
    (recover [] closedLeaf_omega_kind).map
      (fun a => a.val.realize .target) = some closedLeaf := by
  calc
    _ = (readNormal [] closedLeaf).map (fun a => a.realize .target) := by
      simpa [Option.map_map, Function.comp_def] using
        congrArg (Option.map (fun a : Code [] => a.realize .target))
          (recover_from_normal [] closedLeaf_omega_kind closedLeaf_normal .refl)
    _ = some closedLeaf := by rfl

theorem afterProper_recover :
    ∃ binder body, (recover [] afterProper_omega_kind).map Subtype.val = some (.all binder body) := by
  rw [recover_from_normal [] afterProper_omega_kind afterProper_normal .refl]
  exact ⟨_, _, rfl⟩

theorem afterProper_recover_target :
    (recover [] afterProper_omega_kind).map
      (fun a => a.val.realize .target) = some Rigid.unitTy := by
  calc
    _ = (readNormal [] afterProper).map (fun a => a.realize .target) := by
      simpa [Option.map_map, Function.comp_def] using
        congrArg (Option.map (fun a : Code [] => a.realize .target))
          (recover_from_normal [] afterProper_omega_kind afterProper_normal .refl)
    _ = some Rigid.unitTy := by rfl

theorem eliminate_closed_omega
    (h : HasType [] [] m (.all k b)) (u : Ty)
    (hu : F1.HasKind [] u k) :
    HasType [] [] m (instantiate b u) :=
  .inst h (F1.Embedding.hasKind_embed hu)

theorem eliminate_closed_f1
    (h : F1.HasType [] [] m (.all k b)) (u : Ty)
    (hu : F1.HasKind [] u k) :
    F1.HasType [] [] m (instantiate b u) :=
  .inst h hu

theorem closedLeaf_identity_omega :
    HasType [] [] Term.identity closedLeaf := by
  have leaf : HasKind [Rigid.unary, .star]
      (.app (.var 0) (.var 1)) .star :=
    .app (.var rfl) (.var rfl)
  exact .gen (.gen (.lam leaf (.var rfl leaf)))

theorem closedLeaf_identity_f1 :
    F1.HasType [] [] Term.identity closedLeaf := by
  have leaf : F1.HasKind [Rigid.unary, .star]
      (.app (.var 0) (.var 1)) .star :=
    .app (.var rfl) (.var rfl)
  exact .gen (.gen (.lam leaf (.var rfl leaf)))

theorem afterProper_identity_omega :
    HasType [] [] Term.identity afterProper := by
  have leaf : HasKind [Rigid.unary]
      (.app (.var 0) properArgument) .star :=
    .app (.var rfl) (F1.Embedding.hasKind_embed
      (Shared.closed_kind properArgument_kind))
  exact .gen (.lam leaf (.var rfl leaf))

theorem afterProper_identity_f1 :
    F1.HasType [] [] Term.identity afterProper := by
  have leaf : F1.HasKind [Rigid.unary]
      (.app (.var 0) properArgument) .star :=
    .app (.var rfl) (Shared.closed_kind properArgument_kind)
  exact .gen (.lam leaf (.var rfl leaf))

theorem closedLeaf_eliminate_omega :
    HasType [] [] Term.identity afterProper := by
  have h := eliminate_closed_omega closedLeaf_identity_omega
    properArgument properArgument_kind
  rw [closedLeaf_instantiate] at h
  exact h

theorem closedLeaf_eliminate_f1 :
    F1.HasType [] [] Term.identity afterProper := by
  have h := eliminate_closed_f1 closedLeaf_identity_f1
    properArgument properArgument_kind
  rw [closedLeaf_instantiate] at h
  exact h

/-! A fixed closed leaf is the rule-level repair.  Its structural premise
already gives both raw typings through `Deriv.both`; the closed argument can
then be checked independently in the source and target contexts. -/
theorem Producers.Deriv.eliminate_fixed_closed
    {w : List Binder} {ctx : List (Code w)} {m : Term}
    {k : Kind} {b : Ty} (hk : F1.HasKind [] (.all k b) .star)
    (h : Producers.Deriv (w := w) ctx m (.fixed (.all k b) hk))
    (u : Ty) (hu : F1.HasKind [] u k) :
    HasType (kinds .source w) (ctx.map (Code.realize .source)) m
        (instantiate b u) ∧
    F1.HasType (kinds .target w) (ctx.map (Code.realize .target)) m
        (instantiate b u) := by
  exact (h.instFixed hk hu).both

def liveFixedCode : Code [] := .fixed closedLeaf closedLeaf_kind

theorem live_fixed_deriv :
    Producers.Deriv (w := []) [liveFixedCode] (.var 0) liveFixedCode :=
  .var rfl

theorem live_fixed_eliminated :
    HasType [] [closedLeaf] (.var 0) afterProper ∧
    F1.HasType [] [closedLeaf] (.var 0) afterProper := by
  have h := Producers.Deriv.eliminate_fixed_closed closedLeaf_kind
    live_fixed_deriv properArgument properArgument_kind
  rw [closedLeaf_instantiate] at h
  exact h

/-- A function accepts the eliminated value at its literal F₁ type. Both
assumptions are used and the result is a structural judgment, so a surrounding
client can continue after the formerly opaque elimination. -/
theorem pass_fixed_result : Producers.Deriv (w := []) []
    (.lam (.lam (.app (.var 0) (.var 1))))
    (.arr liveFixedCode (.arr (.arr (.fixed afterProper afterProper_kind) ProducersExamples.unitCode)
      ProducersExamples.unitCode)) := by
  apply Producers.Deriv.lam
  apply Producers.Deriv.lam
  refine .app (.var rfl) ?_
  exact .instFixed closedLeaf_kind properArgument_kind (.var rfl)

#guard (recover [] closedLeaf_omega_kind).isSome
#guard (recover [] afterProper_omega_kind).isSome

end FrontierResearch.Lowering.RawRules
