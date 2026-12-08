import FrontierResearch.Problem5.Omega

namespace FrontierResearch.Problem5.F1

open FrontierResearch.Problem5
open Omega

/-- First-order kinds are built from star by curried arrows whose arguments are star.
This is the order-one fragment: star -> star -> star is admitted, while
(star -> star) -> star is rejected. -/
def firstKind : Kind → Bool
  | .star => true
  | .arr .star cod => firstKind cod
  | .arr _ _ => false

class FirstKind (k : Kind) : Prop where
  ok : firstKind k = true

instance : FirstKind .star := ⟨rfl⟩
instance [FirstKind cod] : FirstKind (.arr .star cod) :=
  ⟨by simpa [firstKind] using FirstKind.ok (k := cod)⟩

theorem firstKind_star : FirstKind .star := inferInstance
theorem firstKind_unary : FirstKind (.arr .star .star) := inferInstance

def curriedBinary : Ty :=
  .abs .star (.abs .star (.arr (.var 1) (.arr (.var 0) (.var 1))))

theorem not_firstKind_order_two :
    ¬ FirstKind (.arr (.arr .star .star) .star) := by
  intro h
  simpa [firstKind] using h.ok

/-- Kinding for the order-one fragment. Every generated kind is first-order. -/
inductive HasKind : List Kind → Ty → Kind → Prop where
  | var : d[i]? = some k → [FirstKind k] → HasKind d (.var i) k
  | arr : HasKind d a .star → HasKind d b .star → HasKind d (.arr a b) .star
  | all : [FirstKind k] → HasKind (k :: d) b .star → HasKind d (.all k b) .star
  | abs : [FirstKind j] →
      HasKind (.star :: d) b j → HasKind d (.abs .star b) (.arr .star j)
  | app : [FirstKind j] →
      HasKind d f (.arr .star j) → HasKind d a .star → HasKind d (.app f a) j

theorem curriedBinary_kind :
    HasKind [] curriedBinary (.arr .star (.arr .star .star)) := by
  apply HasKind.abs
  apply HasKind.abs
  exact .arr (.var rfl) (.arr (.var rfl) (.var rfl))

/-- Constructor conversion with no higher-order beta step.
All beta redexes have a star domain and first-order codomain. The
all/abs/app/arr constructors preserve the same first-order syntax, so a
transitive conversion cannot introduce a higher-order redex in the middle. -/
inductive Conv : List Kind → Kind → Ty → Ty → Prop where
  | refl : HasKind d a k → Conv d k a a
  | sym : Conv d k a b → Conv d k b a
  | trans : Conv d k a b → Conv d k b c → Conv d k a c
  | beta : [FirstKind j] →
      HasKind (.star :: d) b j →
      HasKind d a .star →
      HasKind d (instantiate b a) j →
      Conv d j (.app (.abs .star b) a) (instantiate b a)
  | arr : Conv d .star a c → Conv d .star b e →
      Conv d .star (.arr a b) (.arr c e)
  | all : [FirstKind q] → Conv (q :: d) .star a b →
      Conv d .star (.all q a) (.all q b)
  | abs : [FirstKind j] → Conv (.star :: d) j a b →
      Conv d (.arr .star j) (.abs .star a) (.abs .star b)
  | app : [FirstKind j] → Conv d (.arr .star j) f g →
      Conv d .star a b → Conv d j (.app f a) (.app g b)

theorem conv_wellKinded {d : List Kind} {k : Kind} {a b : Ty}
    (h : Conv d k a b) : HasKind d a k ∧ HasKind d b k := by
  induction h with
  | refl h => exact ⟨h, h⟩
  | sym _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | beta hb ha hr => exact ⟨.app (.abs hb) ha, hr⟩
  | arr _ _ ih₁ ih₂ => exact ⟨.arr ih₁.1 ih₂.1, .arr ih₁.2 ih₂.2⟩
  | all _ ih => exact ⟨.all ih.1, .all ih.2⟩
  | abs _ ih => exact ⟨.abs ih.1, .abs ih.2⟩
  | app _ _ ih₁ ih₂ => exact ⟨.app ih₁.1 ih₂.1, .app ih₁.2 ih₂.2⟩

/-- Curry-style F1 subject typing. Terms and type syntax are exactly #5's. -/
inductive HasType : List Kind → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → HasKind d a .star → HasType d g (.var i) a
  | lam : HasKind d a .star → HasType d (a :: g) m b → HasType d g (.lam m) (.arr a b)
  | app : HasType d g f (.arr a b) → HasType d g u a → HasType d g (.app f u) b
  | gen : [FirstKind k] →
      HasType (k :: d) (g.map (Ty.rename Nat.succ)) m b →
      HasType d g m (.all k b)
  | inst : HasType d g m (.all k b) → HasKind d a k →
      HasType d g m (instantiate b a)
  | conv : HasType d g m a → Conv d .star a b → HasKind d b .star →
      HasType d g m b

def FirstContext : List Kind → Prop
  | [] => True
  | k :: d => FirstKind k ∧ FirstContext d

theorem hasKind_first {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) : FirstKind k := by
  induction h <;> infer_instance

def Typable (m : Term) : Prop :=
  ∃ d g a, FirstContext d ∧ (∀ t ∈ g, HasKind d t .star) ∧ HasType d g m a

theorem polymorphicIdentity :
    HasType [] [] Term.identity (.all .star (.arr (.var 0) (.var 0))) :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

theorem no_order_two_constructor :
    ¬ ∃ d, HasKind d (.abs (.arr .star .star) (.var 0))
      (.arr (.arr .star .star) (.arr .star .star)) := by
  rintro ⟨d, h⟩
  cases h

theorem no_high_context :
    ¬ FirstContext [(.arr (.arr .star .star) .star)] := by
  intro h
  exact not_firstKind_order_two h.1

/-- The higher-order argument used by the unindexed-beta counterexample is not
well-kinded in F1, even in a context containing a star. -/
def higherOrderArgument : Ty := .abs (.arr .star .star) (.var 0)

theorem no_high_order_argument :
    ¬ HasKind [.star] higherOrderArgument .star := by
  intro h
  change HasKind [.star] (.abs (.arr .star .star) (.var 0)) .star at h
  cases h

def badBeta : Ty :=
  .app (.abs .star (.var 1)) higherOrderArgument

theorem no_unchecked_high_order_beta :
    ¬ Conv [.star] .star badBeta (.var 0) := by
  intro h
  have source := (conv_wellKinded h).1
  change HasKind [.star]
    (.app (.abs .star (.var 1)) higherOrderArgument) .star at source
  have argument : HasKind [.star] higherOrderArgument .star := by
    cases source with
    | app _ ha => exact ha
  exact no_high_order_argument argument

end FrontierResearch.Problem5.F1
