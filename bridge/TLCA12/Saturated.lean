import TLCA12
import FomegaCollapse.FirstNorm

/-! The saturated syntax from Peng's development has exactly n arguments
at an n-ary connective. This file checks the direction into local F₁ and
the stronger binary conclusion of the general theorem. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering.ConversionReflection (reflect_conv)
open FomegaCollapse hiding Kind Ty

variable {V : World} {K : List FomegaCollapse.Kind} {n : Nat}
  {Γ : Ctx V} {A : FomegaCollapse.Ty V} {m : FomegaCollapse.Tm}

/-- Read a saturated type using a name for each free connective. -/
def satRead (p : Target.Names V K) (T : FomegaCollapse.Ty V) : Ty :=
  read (Target.read p T)

theorem satProper (p : Target.Names V K) (T : FomegaCollapse.Ty V) :
    F1.HasKind (K.map readKind) (satRead p T) .star :=
  readFits (Target.read_fits p T)

/-- Opening a saturated abstraction substitutes all n slots. Its curried
reading reaches the same type by restricted constructor conversion. -/
theorem satOpen (p : Target.Names V K) (t : Tpl V n) (U : FomegaCollapse.Ty (Next V n)) :
    F1.Conv (K.map readKind) .star
      (instantiate (satRead (p.up n) U) (read (Target.readTpl p t)))
      (satRead p (U.sub (FomegaCollapse.Sub.openAt t))) := by
  have raw := readConv (Target.read_open p t U)
  rw [readOpen] at raw
  exact reflect_conv
    (F1.Boundary.kind_instantiate (satProper (p.up n) U) (readFits (Target.readTpl_fits p t)))
    (satProper p _) raw

/-- The same term and every entry of the same context under the chosen naming. -/
theorem fromSaturated (h : FomegaCollapse.Has Γ m A) (p : Target.Names V K) :
    F1.HasType (K.map readKind) (Γ.map (satRead p)) (readTerm m) (satRead p A) := by
  have ht := lowerRanked (h.toRanked p)
  rw [List.map_map] at ht
  exact ht

/-- Stronger form of the direct answer. Even saturated binary choices suffice. -/
theorem toBinary {d g u a} (hg : ∀ t ∈ g, HasKind d t .star) (ht : HasType d g u a) :
    ∃ (Δ : Ctx Target.OnlyBase) (B : FomegaCollapse.Ty Target.OnlyBase),
      Δ.length = g.length ∧ Target.BinaryCtx Δ ∧ Target.Binary B ∧
      Target.Mini Δ (encodeTerm u) B := by
  obtain ⟨Ξ, e⟩ := representCtx hg
  obtain ⟨_, _, src⟩ := encodeTyping ht Ξ e
  obtain ⟨Δ, B, len, hd, hb, t⟩ := FomegaCollapse.binary_collapse src
  exact ⟨Δ, B, by rw [len, ← e, List.length_map], hd, hb, t⟩

/-- The term-context length is an invariant even for an open subject.
Allow arbitrary arities and any supply of free connective names. -/
theorem saturated_iff (u : Term) (l : Nat) :
    (∃ d g a, List.length g = l ∧ F1.FirstContext d ∧
      (∀ t ∈ g, F1.HasKind d t .star) ∧ F1.HasType d g u a) ↔
    ∃ (W : World) (Δ : Ctx W) (B : FomegaCollapse.Ty W), Δ.length = l ∧ FomegaCollapse.Has Δ (encodeTerm u) B := by
  constructor
  · rintro ⟨_, _, _, rfl, _, hg, h⟩
    obtain ⟨Δ, B, len, _, _, ht⟩ := toBinary
      (fun t ht => F1.Embedding.hasKind_embed (hg t ht)) (F1.Embedding.hasType_embed h)
    exact ⟨_, Δ, B, len, ht.has⟩
  · rintro ⟨W, Δ, B, rfl, h⟩
    -- Free names of any arity can all be specialized to the same ground type.
    let s : FomegaCollapse.Sub W Target.OnlyBase := fun ⦃_⦄ _ => .app (.old .b) Fin.elim0
    have ht := fromSaturated (h.sub s) Target.singletonNames
    rw [read_encode] at ht
    refine ⟨[.star], _, _, ?_, ⟨F1.firstKind_star, trivial⟩, ?_, ht⟩
    · simp
    · intro t ht
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp ht
      exact satProper Target.singletonNames T

end TLCA12
