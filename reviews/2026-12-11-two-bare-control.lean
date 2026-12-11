import FrontierResearch.Lowering.BareIdentity
import FrontierResearch.Lowering.FixedConsumer

namespace ClosedConsumerReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering FixedConsumer

abbrev sameDomain := Ty.arr U (.arr U (.arr U U))
def closeCall (body : Term) : Term := .lam (.lam (.app (.lam body) Term.identity))
def closeReduct (body : Term) : Term := .lam (.lam (Subject.inst body Term.identity))
def consumer : Term := .lam (.lam (.lam (.var 0)))

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind [] V .star := .arr ku (.arr ku ku)
private theorem kh : F1.HasKind [] H .star := .arr ku (.arr kv (.arr ku ku))
private theorem ks : F1.HasKind [] sameDomain .star := .arr ku (.arr ku (.arr ku ku))

-- The same actual closed function inhabits both consumer types.
theorem consumer_at_both :
    F1.HasType [] [] consumer H ∧ F1.HasType [] [] consumer sameDomain :=
  ⟨.lam ku (.lam kv (.lam ku (.var rfl ku))), .lam ku (.lam ku (.lam ku (.var rfl ku)))⟩

example : BareIdentity.count 0 twice = 2 ∧ BareIdentity.count 0 mixed = 2 :=
  ⟨rfl, rfl⟩

-- Invert both outer lambdas. Fixing the two domains forces the very open
-- context of the C152 rejection, for every result and ambient kind context.
private theorem frozen (b : Term)
    (reject : ∀ d t, ¬ HasType d [U,H] (.app (.lam b) Term.identity) t) :
    ¬ HasType d [] (closeCall b) (.arr H (.arr U r)) := by
  intro typed
  have kind := LocalKinding.proper typed
  have consumerKind := LocalTrace.left kind
  have tailKind := LocalTrace.right kind
  have inside := IdentityLookup.body_at_arrow typed (by simp) consumerKind tailKind
  have well : ∀ t ∈ [H], HasKind d t .star := by simpa using consumerKind
  exact reject d r (IdentityLookup.body_at_arrow inside well
    (LocalTrace.left tailKind) (LocalTrace.right tailKind))

theorem fixed_domains_fail (d : List Kind) (r : Ty) :
    (¬ HasType d [] (closeCall twice) (.arr H (.arr U r))) ∧
    (¬ HasType d [] (closeCall mixed) (.arr H (.arr U r))) :=
  ⟨frozen twice twice_rejected, frozen mixed mixed_rejected⟩

-- Both reduced closed terms still have their prescribed result with h : H.
theorem fixed_reducts_succeed :
    F1.HasType [] [] (closeReduct twice) (.arr H (.arr U (.arr U U))) ∧
    F1.HasType [] [] (closeReduct mixed) (.arr H (.arr U U)) :=
  ⟨.lam kh (.lam ku fixed_reducts.1), .lam kh (.lam ku fixed_reducts.2)⟩

-- Give x the same declaration U in both bare slots and instantiate it for
-- the additional x y in the mixed case. Both original terms are unchanged.
theorem alternate_domains_succeed :
    F1.HasType [] [] (closeCall twice) (.arr sameDomain (.arr U (.arr U U))) ∧
    F1.HasType [] [] (closeCall mixed) (.arr sameDomain (.arr U U)) := by
  let env := [U,U,sameDomain]
  have h : F1.HasType [] env (.var 2) sameDomain := .var rfl ks
  have x : F1.HasType [] env (.var 0) U := .var rfl ku
  have y : F1.HasType [] env (.var 1) U := .var rfl ku
  have two : F1.HasType [] env twice (.arr U U) := .app (.app h x) x
  have three : F1.HasType [] env mixed U := .app two (.app (.inst x ku) y)
  have idU : F1.HasType [] [U,sameDomain] Term.identity U :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact ⟨.lam ks (.lam ku (.app (.lam ku two) idU)),
    .lam ks (.lam ku (.app (.lam ku three) idU))⟩

-- Supply the actual closed consumer, then the closed identity as y.
example : F1.HasType [] [] (.app (.app (closeCall mixed) consumer) Term.identity) U :=
  .app (.app alternate_domains_succeed.2 consumer_at_both.2) F1.polymorphicIdentity

#print axioms fixed_domains_fail
#print axioms fixed_reducts_succeed
#print axioms alternate_domains_succeed

end ClosedConsumerReview
