import FrontierResearch.Lowering.UniformClients

/-! At each marked term variable, use one closed F₁ declaration P that
can supply its original Fω declaration A. Every lookup then has an exact
Fω proof with ordinary instantiations, even at a higher-order intermediate
type. The whole-client test checks the remaining instantiation nodes. -/
namespace FrontierResearch.Lowering.ReplacementConsumer
open Problem5 Problem5.Omega OmegaTrace ExactLookup LocalReduction

/-- Replay a complete marked lookup at its original result type. Its kind
context, the result, and the arguments in the original lookup are unrestricted. -/
theorem lookup (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a)
    (old : g[i]? = some a) (fresh : e[i]? = some p) (use : HasType d g (.var i) t) :
    Ordinary d e (.var i) t := by
  have request := (SharedLookup.slot_iff (ProducersSyntax.omega_closed (LocalKinding.proper back)) old).mp use
  have answer := OpenObservations.replace_from_closed (F1.Embedding.hasKind_embed kp) back request
  have atP := Shared.closed_kind (d := d) kp
  have changed := (SharedLookup.slot_iff (F1.Embedding.hasKind_embed atP) fresh).mpr answer
  exact ExactLookup.replay (LookupNormalForm.of_hasType changed rfl fresh)
    ⟨.var fresh (F1.Embedding.hasKind_embed atP),rfl⟩ atP .refl

/-- A marked slot exists in both contexts and has one replacement for all
occurrences. Unmarked slots keep their declarations. -/
structure Layout (marks : Nat → Bool) (g e : List Ty) : Prop where
  marked : ∀ i, marks i = true → ∃ a p, g[i]? = some a ∧ e[i]? = some p ∧
    F1.HasKind [] p .star ∧ HasType [] [p] (.var 0) a
  keep : ∀ {i a}, marks i = false → g[i]? = some a → e[i]? = some a

private def under (marks : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => marks i

private theorem under_lam (lay : Layout marks g e) : Layout (under marks) (x :: g) (x :: e) where
  marked i ok := by
    cases i with
    | zero => cases ok
    | succ j => exact lay.marked j ok
  keep := by
    intro i a ok h
    cases i with
    | zero => exact h
    | succ j => exact lay.keep ok h

private theorem shifted_closed (h : HasKind [] t k) : t.rename Nat.succ = t := by
  rw [← ConversionNormal.substVarRename,Shared.closed_omega_sub h]

private theorem under_gen (lay : Layout marks g e) :
    Layout marks (g.map (Ty.rename Nat.succ)) (e.map (Ty.rename Nat.succ)) where
  marked i h := by
    obtain ⟨a,p,old,fresh,kp,back⟩ := lay.marked i h
    refine ⟨a,p,?_,?_,kp,back⟩
    · simpa only [shifted_closed (LocalKinding.proper back)] using Finite.map_getElem? (Ty.rename Nat.succ) old
    · simpa only [shifted_closed (F1.Embedding.hasKind_embed kp)] using Finite.map_getElem? (Ty.rename Nat.succ) fresh
  keep := by
    intro i a ok h
    rw [List.getElem?_map] at h
    obtain ⟨b,look,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Finite.map_getElem? _ (lay.keep ok look)

private def markedSubject (marks : Nat → Bool) : Term → Bool
  | .var i => marks i
  | _ => false

/-- Check only the positions of higher-order instantiations. A complete
lookup at a marked variable consumes its whole chain of type operations. -/
def check (marks : Nat → Bool) (v : Trace d g m t) : Bool :=
  match v with
  | .var _ _ => true
  | .lam _ v => check (under marks) v
  | .app f x => check marks f && check marks x
  | .gen v => check marks v
  | @Trace.inst _ _ subject q _ _ v _ =>
    markedSubject marks subject || (F1.firstKind q && check marks v)
  | .conv v _ _ => check marks v

/-- Rebuild the source tree in the replacement context with no higher-order
term instantiations. All intermediate results stay available in Fω. -/
theorem replay (trace : Trace d g m t) (ok : check marks trace = true) (lay : Layout marks g e) :
    Ordinary d e m t := by
  induction trace generalizing marks e with
  | @var _ i a _ old ka =>
    cases hit : marks i with
    | false => exact ⟨.var (lay.keep hit old) ka,rfl⟩
    | true =>
      obtain ⟨a',p,slot,fresh,kp,back⟩ := lay.marked i hit
      exact lookup kp back slot fresh (.var old ka)
  | lam ka _ ih =>
    obtain ⟨v,h⟩ := ih ok (under_lam lay)
    exact ⟨.lam ka v,h⟩
  | app _ _ ihf ihx =>
    obtain ⟨ofn,ox⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,hf⟩ := ihf ofn lay
    obtain ⟨x,hx⟩ := ihx ox lay
    exact ⟨.app f x,Bool.and_eq_true_iff.mpr ⟨hf,hx⟩⟩
  | gen _ ih =>
    obtain ⟨v,h⟩ := ih ok (under_gen lay)
    exact ⟨.gen v,h⟩
  | @inst _ _ subject q _ _ v hk ih =>
    rcases Bool.or_eq_true_iff.mp ok with marked | ordinary
    · cases subject with
      | var i =>
        obtain ⟨a,p,old,fresh,kp,back⟩ := lay.marked i marked
        exact lookup kp back old fresh (.inst v.typing hk)
      | lam | app => cases marked
    · obtain ⟨first,child⟩ := Bool.and_eq_true_iff.mp ordinary
      obtain ⟨body,hb⟩ := ih child lay
      exact ⟨.inst body hk,Bool.and_eq_true_iff.mpr ⟨hb,first⟩⟩
  | conv _ eq kt ih =>
    obtain ⟨v,good⟩ := ih ok lay
    exact ⟨.conv v eq kt,good⟩

/-- Mark the variable bound by the outermost client lambda. -/
def headOnly : Nat → Bool
  | 0 => true
  | _+1 => false

private theorem head_layout (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a) :
    Layout headOnly (a :: g) (p :: g) where
  marked i h := by
    cases i with
    | zero => exact ⟨a,p,rfl,rfl,kp,back⟩
    | succ => cases h
  keep := by
    intro i x ok look
    cases i with
    | zero => cases ok
    | succ => exact look

/-- Restore the original application. The producer is any closed supplier
of P and every call in the client shares its one declaration. -/
theorem whole (supplier : F1.HasType [] [] u p) (back : HasType [] [p] (.var 0) a)
    (client : Trace d (a :: g) body t) (ok : check headOnly client = true) :
    Ordinary d g (.app (.lam body) u) t := by
  have kp := F1.Boundary.typing_is_proper supplier
  obtain ⟨v,hv⟩ := replay client ok (head_layout kp back)
  obtain ⟨s,hs⟩ := LocalReduction.embed (IdentityClientTraces.closed_in (d := d) (g := g) supplier)
  exact ⟨.app (.lam (F1.Embedding.hasKind_embed (Shared.closed_kind kp)) v) s,Bool.and_eq_true_iff.mpr ⟨hv,hs⟩⟩

/-- The unrestricted intermediates disappear when the ordinary proof is
projected. A well-formed external term context suffices for typability. -/
theorem whole_typable (supplier : F1.HasType [] [] u p) (back : HasType [] [p] (.var 0) a)
    (client : Trace d (a :: g) body t) (ok : check headOnly client = true)
    (wf : ∀ x ∈ g, HasKind d x .star) : F1.Typable (.app (.lam body) u) :=
  (LocalReduction.typable_iff_ordinary_proof _).mpr ⟨d,g,t,wf,whole supplier back client ok⟩

end FrontierResearch.Lowering.ReplacementConsumer
