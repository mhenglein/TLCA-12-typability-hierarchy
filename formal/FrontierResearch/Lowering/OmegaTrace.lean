import FrontierResearch.Problem5.Omega

/-! A proof-relevant copy of the six Curry-style Fω term rules. Two proof
trees of one sequent may use different intermediate constructor arguments.
The underlying kind and conversion certificates remain propositions. -/
namespace FrontierResearch.Lowering.OmegaTrace

open Problem5 Problem5.Omega

inductive Trace : List Kind → List Ty → Term → Ty → Type where
  | var : g[i]? = some a → HasKind d a .star → Trace d g (.var i) a
  | lam : HasKind d a .star → Trace d (a :: g) m b → Trace d g (.lam m) (.arr a b)
  | app : Trace d g m (.arr a b) → Trace d g u a → Trace d g (.app m u) b
  | gen : Trace (k :: d) (g.map (Ty.rename Nat.succ)) m b → Trace d g m (.all k b)
  | inst : Trace d g m (.all k b) → HasKind d a k → Trace d g m (instantiate b a)
  | conv : Trace d g m a → Conv a b → HasKind d b .star → Trace d g m b

theorem Trace.typing (t : Trace d g m a) : HasType d g m a := by
  induction t with
  | var h ka => exact .var h ka
  | lam ka _ ih => exact .lam ka ih
  | app _ _ f u => exact .app f u
  | gen _ ih => exact .gen ih
  | inst _ ka ih => exact .inst ih ka
  | conv _ eq kb ih => exact .conv ih eq kb

theorem trace_iff : Nonempty (Trace d g m a) ↔ HasType d g m a := by
  refine ⟨fun ⟨t⟩ => t.typing, ?_⟩
  intro h
  induction h with
  | var h ka => exact ⟨.var h ka⟩
  | lam ka _ ih => obtain ⟨t⟩ := ih; exact ⟨.lam ka t⟩
  | app _ _ f u => obtain ⟨f⟩ := f; obtain ⟨u⟩ := u; exact ⟨.app f u⟩
  | gen _ ih => obtain ⟨t⟩ := ih; exact ⟨.gen t⟩
  | inst _ ka ih => obtain ⟨t⟩ := ih; exact ⟨.inst t ka⟩
  | conv _ eq kb ih => obtain ⟨t⟩ := ih; exact ⟨.conv t eq kb⟩

end FrontierResearch.Lowering.OmegaTrace
