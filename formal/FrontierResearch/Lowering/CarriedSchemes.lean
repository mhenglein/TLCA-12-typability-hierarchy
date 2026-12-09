import FrontierResearch.Lowering.Interfaces
import FrontierResearch.Lowering.OmegaTrace

/-! A source-side fragment where one higher-order scheme may be carried through
an application before it is instantiated.  The declaration is represented by
an `Interfaces.Scheme`; ordinary declarations remain genuine first-order
`Interface.proper` values, so applications such as `g X` are not hidden.

`CarriedClient` is an alias for the raw client grammar from `Interfaces`: its
constructors are source-side lookup, lambda, application, instantiation and
conversion.  The theorem below derives the first-order typing from that raw
derivation; no target typing is supplied as a premise.  `source_trace` makes
the source-side status explicit by recovering an ordinary `OmegaTrace.Trace`.
-/
namespace FrontierResearch.Lowering.CarriedSchemes

open Problem5 Problem5.Omega
open OmegaTrace Shared Interfaces

abbrev CarriedClient {d : List Kind} := Interfaces.Client (d := d)

def carriedScheme (g : Ty) (hg : F1.HasKind d g Rigid.unary) : Scheme d :=
  ⟨g, hg, functionPattern⟩

def computedProper (g : Ty) (hg : F1.HasKind d g Rigid.unary)
    (b : Ty) (hb : F1.HasKind (Rigid.unary :: d) b .star) : Interface d :=
  .proper (instantiate b g) (F1.Boundary.kind_instantiate hb hg)

def carriedReturnType (g : Ty) (hg : F1.HasKind d g Rigid.unary)
    (b : Ty) (hb : F1.HasKind (Rigid.unary :: d) b .star) : Interface d :=
  .arr (functionScheme hg)
    (.arr (.arr (functionScheme hg) (functionScheme hg))
      (.arr (computedProper g hg b hb) (computedProper g hg b hb)))

/- The high value is computed by `f p`; only then is its returned scheme
   instantiated at `b`.  This is a separate theorem from the direct-use rule
   in C020. -/
theorem computed_return_use (hg : F1.HasKind d g Rigid.unary)
    (hb : F1.HasKind (Rigid.unary :: d) b .star) :
    CarriedClient [] Interfaces.returnedScheme (carriedReturnType g hg b hb) := by
  unfold carriedReturnType Interfaces.returnedScheme
  apply Interfaces.Client.lam
  apply Interfaces.Client.lam
  apply Interfaces.Client.lam
  have ret : CarriedClient
      [computedProper g hg b hb,
        .arr (functionScheme hg) (functionScheme hg), functionScheme hg]
      (.app (.var 1) (.var 2)) (functionScheme hg) :=
    .app (.var rfl) (.var rfl)
  have arg : CarriedClient
      [computedProper g hg b hb,
        .arr (functionScheme hg) (functionScheme hg), functionScheme hg]
      (.var 0) (computedProper g hg b hb) := by
    apply Client.var
    rfl
  exact .app (.inst ret hb) arg

/- The same raw derivation has both source and first-order readings.  The
   source result keeps the high scheme; the target replaces it by the ordinary
   scheme and keeps the computed ordinary value literally. -/
theorem computed_return_both (hg : F1.HasKind d g Rigid.unary)
    (hb : F1.HasKind (Rigid.unary :: d) b .star) :
    HasType d [] Interfaces.returnedScheme
        (carriedReturnType g hg b hb).source ∧
      F1.HasType d [] Interfaces.returnedScheme
        (carriedReturnType g hg b hb).target :=
  (computed_return_use hg hb).both

/- `Client.both` is a whole-derivation theorem.  This wrapper records the
   exact source fragment used here and makes the absence of a target premise
   visible at the call site. -/
theorem whole_derivation
    (h : CarriedClient (d := d) ctx m a) :
    HasType d (ctx.map Interface.source) m a.source ∧
      F1.HasType d (ctx.map Interface.target) m a.target :=
  h.both

theorem source_trace
    (h : CarriedClient (d := d) ctx m a) :
    Nonempty (Trace d (ctx.map Interface.source) m a.source) :=
  (OmegaTrace.trace_iff.mpr h.both.1)

/- The ordinary quantifier is closed at the exact scope of the raw client.  It
   is allowed only when the client term context is empty; this is the same
   scope discipline as `Interfaces.generalize_closed`. -/
theorem ordinary_quantifier [F1.FirstKind k]
    (h : CarriedClient (d := k :: d) [] m a) :
    HasType d [] m (.all k a.source) ∧
      F1.HasType d [] m (.all k a.target) :=
  Interfaces.generalize_closed h

/- A live ordinary constructor `g` and ordinary type `X` occur in the body
   supplied to the carried high scheme.  In the body context
   `[unary, star, unary]`, indices 2 and 1 denote `g` and `X`; index 0 is the
   high argument introduced by the scheme instantiation and is deliberately
   unused. -/
abbrev liveKinds : List Kind := [Rigid.unary]
abbrev liveG : Ty := .var 1
abbrev liveBody : Ty := .app (.var 2) (.var 1)

theorem liveG_kind : F1.HasKind [Kind.star, Rigid.unary] liveG Rigid.unary :=
  .var rfl

theorem liveBody_kind :
    F1.HasKind (Rigid.unary :: [Kind.star, Rigid.unary]) liveBody .star := by
  exact .app (.var rfl) (.var rfl)

theorem live_computed_value :
    instantiate liveBody liveG = .app (.var 1) (.var 0) := by
  rfl

def liveReturnType : Interface [Kind.star, Rigid.unary] :=
  carriedReturnType liveG liveG_kind liveBody liveBody_kind

theorem live_computed_return_both :
    HasType [Kind.star, Rigid.unary] [] Interfaces.returnedScheme
        liveReturnType.source ∧
      F1.HasType [Kind.star, Rigid.unary] [] Interfaces.returnedScheme
        liveReturnType.target := by
  exact computed_return_both liveG_kind liveBody_kind

/- Closing the ordinary X binder yields a literal `∀X. ... g X ...` target;
   the source and target quantifiers use the same shifted scope. -/
abbrev quantifiedG : Ty := .var 1
abbrev quantifiedBody : Ty := .app (.var 2) (.var 1)

theorem quantifiedG_kind : F1.HasKind [Kind.star, Rigid.unary] quantifiedG Rigid.unary :=
  .var rfl

theorem quantifiedBody_kind :
    F1.HasKind (Rigid.unary :: [Kind.star, Rigid.unary]) quantifiedBody .star := by
  exact .app (.var rfl) (.var rfl)

def quantifiedReturnType : Interface [Kind.star, Rigid.unary] :=
  carriedReturnType quantifiedG quantifiedG_kind quantifiedBody quantifiedBody_kind

theorem quantified_carried_return_both :
    HasType [Rigid.unary] [] Interfaces.returnedScheme
        (.all Kind.star quantifiedReturnType.source) ∧
      F1.HasType [Rigid.unary] [] Interfaces.returnedScheme
        (.all Kind.star quantifiedReturnType.target) := by
  exact ordinary_quantifier (computed_return_use quantifiedG_kind quantifiedBody_kind)

def literalLowScheme : Ty :=
  .all Kind.star (.arr (.var 0) (.var 0))

def literalTarget : Ty :=
  .all Kind.star
    (.arr literalLowScheme
      (.arr (.arr literalLowScheme literalLowScheme)
        (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)))))

theorem quantified_target_literal :
    (.all Kind.star quantifiedReturnType.target) = literalTarget := by
  rfl

theorem quantified_literal_f1 :
    F1.HasType [Rigid.unary] [] Interfaces.returnedScheme literalTarget := by
  rw [← quantified_target_literal]
  exact (quantified_carried_return_both).2

end FrontierResearch.Lowering.CarriedSchemes
