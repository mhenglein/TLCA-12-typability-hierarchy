import FrontierResearch.Lowering.OmegaTrace
import FrontierResearch.Lowering.LocalClasses

/-! A raw source-side witness for carrying a higher-order scheme.

The term below first computes `f p`, where the result is a high scheme, then
instantiates that result with a live ordinary type `g X`.  The proof uses the
six raw `OmegaTrace.Trace` rules only: variables, application, instantiation,
conversion, and two lambdas.  `LocalClasses.covered_accepts` supplies the
source-side uniform instance check, and `LocalTrace.lower` supplies the
first-order result.  There is no target typing premise and no interface-level
wrapper in this file.
-/
namespace FrontierResearch.Lowering.CarriedSchemes.RawExample

open Problem5 Problem5.Omega
open Shared OmegaTrace LocalKinding LocalProjection LocalClasses LocalTrace

abbrev kinds : List Kind := [Kind.star, Rigid.unary]
abbrev liveG : Ty := .var 1
abbrev liveX : Ty := .var 0
abbrev liveB : Ty := .app liveG liveX
abbrev carriedS : Ty := Shared.highScheme Conversion.identity functionPattern
abbrev carriedBody : Ty :=
  .arr (.app (.var 0) Conversion.identity) (.app (.var 0) Conversion.identity)
abbrev carriedF : Ty := .abs Rigid.unary (liveB.rename Nat.succ)

/- The raw term is `λS. λf. λx. (f S) x`. -/
abbrev carriedTerm : Term :=
  .lam (.lam (.lam (.app (.app (.var 1) (.var 2)) (.var 0))))
abbrev carriedType : Ty :=
  .arr carriedS
    (.arr (.arr carriedS carriedS) (.arr liveB liveB))

theorem live_g_kind : HasKind kinds liveG Rigid.unary := .var rfl

theorem live_x_kind : HasKind kinds liveX .star := .var rfl

theorem live_b_kind : HasKind kinds liveB .star :=
  .app live_g_kind live_x_kind

theorem identity_kind_source : HasKind kinds Conversion.identity Rigid.unary := by
  exact ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed Conversion.identity_kind)

theorem identity_kind_high :
    HasKind (Rigid.high :: kinds) Conversion.identity Rigid.unary := by
  exact ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed Conversion.identity_kind)

theorem scheme_kind : HasKind kinds carriedS .star := by
  apply HasKind.all
  exact .arr
    (.app (.var rfl) identity_kind_high)
    (.app (.var rfl) identity_kind_high)

theorem body_kind : HasKind (Rigid.high :: kinds) carriedBody .star := by
  exact .arr
    (.app (.var rfl) (.abs (.var rfl)))
    (.app (.var rfl) (.abs (.var rfl)))

theorem f_kind : HasKind kinds carriedF Rigid.high := by
  apply HasKind.abs
  exact ProducersSyntax.omega_rename live_b_kind
    (r := Nat.succ) (fun {_ _} h => h)

theorem f_identity_beta :
    Conv (.app carriedF Conversion.identity) liveB := by
  change Conv
    (.app (.abs Rigid.unary (.app (.var 2) (.var 1))) Conversion.identity)
    (.app (.var 1) (.var 0))
  exact .beta

/- The six-rule source derivation for `λS. λf. λx. (f S) x`. -/
def sourceTrace : Trace kinds [] carriedTerm carriedType := by
  have p : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.var 2) carriedS := .var rfl scheme_kind
  have f : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.var 1) (.arr carriedS carriedS) :=
    .var rfl (.arr scheme_kind scheme_kind)
  have fp : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.app (.var 1) (.var 2)) carriedS := .app f p
  have inst : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.app (.var 1) (.var 2))
      (.arr (.app carriedF Conversion.identity) (.app carriedF Conversion.identity)) := by
    have h := Trace.inst fp f_kind
    change Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.app (.var 1) (.var 2))
      (.arr (.app carriedF Conversion.identity) (.app carriedF Conversion.identity)) at h
    exact h
  have x : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.var 0) (.app carriedF Conversion.identity) := by
    exact .conv (.var rfl live_b_kind) (.sym f_identity_beta)
      (by exact .app f_kind identity_kind_source)
  have app : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.app (.app (.var 1) (.var 2)) (.var 0))
      (.app carriedF Conversion.identity) := .app inst x
  have body : Trace kinds [liveB, .arr carriedS carriedS, carriedS]
      (.app (.app (.var 1) (.var 2)) (.var 0)) liveB := by
    exact .conv app f_identity_beta live_b_kind
  have lx : Trace kinds [.arr carriedS carriedS, carriedS]
      (.lam (.app (.app (.var 1) (.var 2)) (.var 0))) (.arr liveB liveB) :=
    .lam live_b_kind body
  have lf : Trace kinds [carriedS]
      (.lam (.lam (.app (.app (.var 1) (.var 2)) (.var 0))))
      (.arr (.arr carriedS carriedS) (.arr liveB liveB)) :=
    .lam (.arr scheme_kind scheme_kind) lx
  exact .lam scheme_kind lf

theorem sourceTrace_typing :
    HasType kinds [] carriedTerm carriedType := sourceTrace.typing

theorem sourceTrace_covered : covered sourceTrace := by
  have hi : InstanceClass kinds Rigid.high
      (functionPattern.fill (.app (.var 0) Conversion.identity)) carriedF :=
    .uniform functionPattern identity_kind_high .refl
  simp [sourceTrace, covered, id, hi]

theorem sourceTrace_accepts : accepts sourceTrace = true :=
  covered_accepts sourceTrace sourceTrace_covered

theorem sourceTrace_lowered :
    F1.HasType (kinds.map cut) [] carriedTerm
      (project (proper sourceTrace.typing)) :=
  LocalTrace.lower sourceTrace sourceTrace_accepts .nil

/- A parametric form of the same uniform-instance step.  It accepts any
   covered raw derivation of a high scheme whose body matches a pattern after
   applying an ordinary `G`, then instantiates it with any well-kinded high
   argument `F`.  The term context and target environment stay arbitrary. -/
theorem uniform_instance_accepts
    {d : List Kind} {ctx : List Ty} {m : Term} {b F G : Ty}
    (p : Pattern)
    (t : Trace d ctx m (.all Rigid.high b))
    (ht : covered t)
    (hG : HasKind (Rigid.high :: d) G Rigid.unary)
    (hb : Conv b (p.fill (.app (.var 0) G)))
    (hF : HasKind d F Rigid.high) :
    accepts (Trace.inst t hF) = true := by
  exact covered_accepts _ ⟨ht, .uniform p hG hb⟩

theorem uniform_instance_lowered
    {d : List Kind} {ctx e : List Ty} {m : Term} {b F G : Ty}
    (p : Pattern)
    (t : Trace d ctx m (.all Rigid.high b))
    (ht : covered t)
    (hG : HasKind (Rigid.high :: d) G Rigid.unary)
    (hb : Conv b (p.fill (.app (.var 0) G)))
    (hF : HasKind d F Rigid.high)
    (env : Env d ctx e) :
    F1.HasType (d.map cut) e m
      (project (proper (Trace.inst t hF).typing)) :=
  LocalTrace.lower _ (uniform_instance_accepts p t ht hG hb hF) env

abbrev projectedLow : Ty :=
  .all Kind.star (.arr (.var 0) (.var 0))

abbrev projectedTarget : Ty :=
  .arr projectedLow
    (.arr (.arr projectedLow projectedLow) (.arr liveB liveB))

theorem carried_type_kind : HasKind kinds carriedType .star :=
  .arr scheme_kind
    (.arr (.arr scheme_kind scheme_kind) (.arr live_b_kind live_b_kind))

theorem scheme_project : project scheme_kind = projectedLow := by
  have leaf : ConversionNormal.BetaNormal
      (.app (.var 0) Conversion.identity) := by
    exact .app .var (.abs .var) (by intro q b h; cases h)
  have normal : ConversionNormal.BetaNormal carriedS := by
    change ConversionNormal.BetaNormal
      (.all Rigid.high
        (.arr (.app (.var 0) Conversion.identity)
          (.app (.var 0) Conversion.identity)))
    exact .all (.arr leaf leaf)
  have keyeq := key_of_normal scheme_kind normal (.refl)
  unfold project
  rw [keyeq]
  rfl

theorem live_b_project : project live_b_kind = liveB := by
  have normal : ConversionNormal.BetaNormal liveB := by
    exact .app .var .var (by intro q b h; cases h)
  have keyeq := key_of_normal live_b_kind normal (.refl)
  unfold project
  rw [keyeq]
  rfl

theorem sourceTrace_projection :
    project (proper sourceTrace.typing) = projectedTarget := by
  have he : proper sourceTrace.typing = carried_type_kind :=
    Subsingleton.elim _ _
  rw [he]
  have h1 : project carried_type_kind =
      .arr (project scheme_kind)
        (project (.arr (.arr scheme_kind scheme_kind)
          (.arr live_b_kind live_b_kind))) :=
    project_arr scheme_kind (.arr (.arr scheme_kind scheme_kind)
      (.arr live_b_kind live_b_kind))
  rw [h1]
  rw [project_arr (.arr scheme_kind scheme_kind)
    (.arr live_b_kind live_b_kind)]
  rw [project_arr scheme_kind scheme_kind]
  rw [project_arr live_b_kind live_b_kind]
  rw [scheme_project, live_b_project]

theorem lowered_literal_target :
    F1.HasType (kinds.map cut) [] carriedTerm projectedTarget := by
  rw [← sourceTrace_projection]
  exact sourceTrace_lowered

end FrontierResearch.Lowering.CarriedSchemes.RawExample
