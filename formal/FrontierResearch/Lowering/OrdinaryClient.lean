import FrontierResearch.Lowering.OmegaTrace
import FrontierResearch.Lowering.Representability
import FrontierResearch.Lowering.ProducersSyntax

/-! Lower a distinguished shared declaration while retaining ordinary F₁
polymorphism on the rest of the raw proof. A high lookup instantiates and
converts to an ordinary result. That result determines a usable component. -/
namespace FrontierResearch.Lowering.OrdinaryClient

open Problem5 Problem5.Omega OmegaTrace Shared ConversionNormal
open Representability (inferKind infer_iff)

private theorem normal_fill (p : Pattern) (h : BetaNormal t) : BetaNormal (p.fill t) := by
  induction p with
  | hole => exact h
  | arr _ _ l r => exact .arr l r

private theorem kind_hole (p : Pattern) (h : F1.HasKind d (p.fill t) .star) : F1.HasKind d t .star := by
  induction p with
  | hole => exact h
  | arr _ _ ih _ => cases h with | arr left _ => exact ih left

/-- If the whole repeated arrow pattern converts to a first-order type,
the normal form of the actual component is itself a first-order type. -/
theorem component_from_endpoint (p : Pattern) (ht : HasKind d t .star)
    (hb : F1.HasKind d b .star) (eq : Conv (p.fill t) b) :
    F1.HasKind d (ConversionKeys.key ht).val .star := by
  let kt := ConversionKeys.key ht
  let kb := ConversionKeys.key (F1.Embedding.hasKind_embed hb)
  have e : Conv (p.fill kt.val) kb.val := (p.congr kt.property.2.sym).trans (eq.trans kb.property.2)
  obtain ⟨_, left, right⟩ := ConversionCore.convJoin e
  have same := (normalStarEq (normal_fill p kt.property.1) left).symm.trans (normalStarEq kb.property.1 right)
  exact kind_hole p (same ▸ (F1.conv_wellKinded (ConversionReflection.key_in_f1 hb)).2)

private theorem low_kind (p : Pattern) : F1.HasKind d (lowScheme p) .star := .all (p.kind (.var rfl))

/-- Indexed by the marked term declaration and the actual source proof.
Ordinary rule checks inspect raw kind tags and raw types, including g X. -/
inductive Matches (g : Ty) (p : Pattern) :
    {d : List Kind} → {ctx : List Ty} → {m : Term} → {a : Ty} → Nat → Trace d ctx m a → Prop where
  | var {i mark : Nat} (look : ctx[i]? = some a) (hk : HasKind d a .star)
      (other : mark ≠ i) (ok : inferKind d a = some .star) :
      Matches g p mark (.var look hk)
  | lam {mark : Nat} (hk : HasKind d a .star) (ok : inferKind d a = some .star)
      {t : Trace d (a :: ctx) m b} : Matches g p (mark + 1) t → Matches g p mark (.lam hk t)
  | app {tf : Trace d ctx f (.arr a b)} {tu : Trace d ctx u a} :
      Matches g p mark tf → Matches g p mark tu → Matches g p mark (.app tf tu)
  | gen {ctx : List Ty} {t : Trace (k :: d) (ctx.map (Ty.rename Nat.succ)) m b} (ok : F1.firstKind k = true) :
      Matches g p mark t → Matches g p mark (.gen t)
  | inst {t : Trace d ctx m (.all k b)} (hu : HasKind d a k) (ok : inferKind d a = some k) :
      Matches g p mark t → Matches g p mark (.inst t hu)
  | conv {t : Trace d ctx m a} (eq : Conv a b) (hb : HasKind d b .star) (ok : inferKind d b = some .star) :
      Matches g p mark t → Matches g p mark (.conv t eq hb)
  | use (look : ctx[mark]? = some (highScheme g p)) (hk : HasKind d (highScheme g p) .star)
      (hf : HasKind d f Rigid.high)
      (eq : Conv (instantiate (p.fill (.app (.var 0) g)) f) b) (hb : HasKind d b .star)
      (ok : inferKind d b = some .star) :
      Matches g p mark (.conv (.inst (.var look hk) hf) eq hb)

private theorem lower_use {ctx : List Ty} (p : Pattern) (hg : HasKind [] g Rigid.unary) (hf : HasKind d f Rigid.high)
    (eq : Conv (instantiate (p.fill (.app (.var 0) g)) f) b) (hb : F1.HasKind d b .star)
    (source : ctx[i]? = some (highScheme g p)) :
    F1.HasType d (ctx.set i (lowScheme p)) (.var i) b := by
  have arg : HasKind d (.app f g) .star := .app hf (ProducersSyntax.omega_closed hg)
  have output : Conv (p.fill (.app f g)) b := by
    simpa only [instantiate, Pattern.sub, Ty.subst, Shared.closed_omega_sub hg] using eq
  let key := ConversionKeys.key arg
  have ordinary : F1.HasKind d key.val .star := component_from_endpoint p arg hb output
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp source
  have look : (ctx.set i (lowScheme p))[i]? = some (lowScheme p) :=
    List.getElem?_set_self bound
  have v : F1.HasType d (ctx.set i (lowScheme p)) (.var i) (lowScheme p) := .var look (low_kind p)
  have used : F1.HasType d (ctx.set i (lowScheme p)) (.var i) (p.fill key.val) := by
    simpa only [lowScheme, instantiate, Pattern.sub, Ty.subst] using F1.HasType.inst v ordinary
  exact .conv used (ConversionReflection.reflect_conv (p.kind ordinary) hb
    ((p.congr key.property.2.sym).trans output)) hb

/-- Every ordinary intermediate type and the final result survive literally.
The marked source declaration has one shared first-order replacement. -/
theorem lower (hg : HasKind [] g Rigid.unary) {t : Trace d ctx m a} (h : Matches g p mark t) :
    F1.HasType d (ctx.set mark (lowScheme p)) m a := by
  induction h with
  | var look _ other ok =>
    exact .var (by rw [List.getElem?_set_ne other]; exact look) (infer_iff.mp ok)
  | lam _ ok _ ih => exact .lam (infer_iff.mp ok) ih
  | app _ _ f u => exact .app f u
  | @gen k d ctx m b t mark ok _ ih =>
    letI : F1.FirstKind k := ⟨ok⟩
    apply F1.HasType.gen
    have closed : (lowScheme p).rename Nat.succ = lowScheme p := by
      rw [← ConversionNormal.substVarRename, Shared.closed_sub (low_kind (d := []) p)]
    simpa only [List.map_set, closed] using ih
  | inst _ ok _ ih => exact .inst ih (infer_iff.mp ok)
  | conv eq _ ok _ ih =>
    have hk := infer_iff.mp ok
    exact .conv ih (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper ih) hk eq) hk
  | use look _ hf eq _ ok => exact lower_use p hg hf eq (infer_iff.mp ok) look

theorem close_shared (hg : HasKind [] g Rigid.unary) {t : Trace d (highScheme g p :: ctx) m a}
    (h : Matches g p 0 t) : F1.HasType d ctx (.lam m) (.arr (lowScheme p) a) :=
  .lam (low_kind p) (lower hg h)

/-- With well-formed ordinary starting declarations, the open-subject
typability judgment follows as well as the original source judgment. -/
theorem close_typable (hg : HasKind [] g Rigid.unary) (hd : F1.FirstContext d)
    (ordinary : ∀ x ∈ ctx, inferKind d x = some .star)
    {t : Trace d (highScheme g p :: ctx) m a} (h : Matches g p 0 t) :
    HasType d ctx (.lam m) (.arr (highScheme g p) a) ∧ F1.Typable (.lam m) := by
  have use : HasKind (Rigid.high :: d) (.app (.var 0) g) .star :=
    .app (.var rfl) (ProducersSyntax.omega_closed hg)
  exact ⟨.lam (.all (p.omegaKind use)) t.typing,
    ⟨d, ctx, _, hd, fun x hx => infer_iff.mp (ordinary x hx), close_shared hg h⟩⟩

end FrontierResearch.Lowering.OrdinaryClient
