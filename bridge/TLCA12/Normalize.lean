import TLCA12.RankedInput
import TLCA12.Saturated

/-! Recover a saturated derivation from a given curried derivation without
using collapse. Read each normal type back into the original kind context. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering.ConversionReflection (reflect_conv)
open FomegaCollapse hiding Kind Ty

variable {d : List Kind} {g : List Ty} {a : Ty} {m : Term}

private theorem mapKinds (d : List Kind) : (d.map encodeKind).map readKind = d := by
  induction d <;> simp_all only [List.map_nil, List.map_cons, read_encodeKind]

abbrev Connectives (d : List Kind) := Target.FirstWorld (d.map encodeKind)

def normalRead (d : List Kind) (A : FomegaCollapse.Ty (Connectives d)) :=
  satRead (Target.firstNames (d.map encodeKind)) A

private theorem agrees {c : Con (d.map encodeKind) .star} {A : FomegaCollapse.Ty (Connectives d)}
    (e : read c = a) (hc : c.Fits 1)
    (h : c.Conv (Target.read (Target.firstNames (d.map encodeKind)) A)) :
    F1.Conv d .star a (normalRead d A) := by
  have ok := reflect_conv (readFits hc) (satProper (Target.firstNames _) A) (readConv h)
  rw [mapKinds, e] at ok
  exact ok

private theorem ctxFits {Ξ : OCtx (d.map encodeKind)} (e : Ξ.map read = g)
    (hg : ∀ t ∈ g, F1.HasKind d t .star) : ∀ c ∈ Ξ, c.Fits 1 := by
  intro c hc
  obtain ⟨b, eb, hb⟩ := representFits (hg (read c) (e ▸ List.mem_map.mpr ⟨c, hc, rfl⟩))
  cases read_injective (a := b) (b := c) eb
  exact hb

/-- Every context slot and the result agree by *restricted* conversion.
FirstWorld indexes each connective by its original position and arity. -/
theorem toSaturated (hg : ∀ t ∈ g, F1.HasKind d t .star) (ht : F1.HasType d g m a) :
    ∃ (Δ : Ctx (Connectives d)) (B : FomegaCollapse.Ty (Connectives d)),
      FomegaCollapse.Has Δ (encodeTerm m) B ∧ F1.Conv d .star a (normalRead d B) ∧
      Δ.length = g.length ∧ ∀ (i : Nat) t, g[i]? = some t →
        ∃ T, Δ[i]? = some T ∧ F1.Conv d .star t (normalRead d T) := by
  obtain ⟨Ξ, e⟩ := representCtx (fun t h => F1.Embedding.hasKind_embed (hg t h))
  obtain ⟨c, ec, src⟩ := encodeRanked ht Ξ e
  have hk := ctxFits e hg
  obtain ⟨Δ, rel⟩ := Target.ReadCtx.of_fits (Target.first_full _) hk
  obtain ⟨B, out, cv⟩ := src.toHas _ (Target.first_full _) (Target.first_faithful _) rel
  refine ⟨Δ, B, out, agrees ec src.fits cv, by rw [rel.length, ← e, List.length_map], ?_⟩
  intro i t h
  rw [← e, List.getElem?_map] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨T, lookup, eq⟩ := rel.get hx
  exact ⟨T, lookup, agrees rfl (hk x (List.mem_of_getElem? hx)) eq⟩

end TLCA12
