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
open ProducersSyntax ProducersReadback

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

def codeTag : Code w → Nat
  | .fixed _ _ => 0
  | .var _ => 1
  | .arr _ _ => 2
  | .all _ _ => 3

theorem closedLeaf_code_source : closedLeafCode.realize .source = closedLeaf := by
  rfl

theorem closedLeaf_code_target : closedLeafCode.realize .target = closedLeaf := by
  rfl

theorem afterProper_code_source : afterProperCode.realize .source = afterProper := by
  rfl

theorem afterProper_code_target : afterProperCode.realize .target = Rigid.unitTy := by
  rfl

theorem closedLeaf_recover :
    (recover [] closedLeaf_omega_kind).map (fun a => codeTag a.val) = some 0 := by
  native_decide

theorem afterProper_recover :
    (recover [] afterProper_omega_kind).map (fun a => codeTag a.val) = some 3 := by
  native_decide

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

#guard (recover [] closedLeaf_omega_kind).isSome
#guard (recover [] afterProper_omega_kind).isSome

end FrontierResearch.Lowering.RawRules
