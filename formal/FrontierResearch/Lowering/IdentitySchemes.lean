import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.ConversionReflection
import FrontierResearch.Lowering.SingleObservation
import FrontierResearch.Lowering.LocalReduction

/-! One declaration for the identity must keep one restriction on the outer
arrow at every use, even if the declaration quantifies over higher kinds. -/
namespace FrontierResearch.Lowering.IdentitySchemes

open Problem5 Problem5.Omega ConversionCore NormalSpine NormalInversion
open FiniteClients (oneSub)
open OmegaTrace (Trace)
open LocalReduction (firstOnly)

private def Quantified (t : Ty) := ∃ k b, Conv (.all k b) t

private theorem Quantified.conv (h : Quantified t) (cv : Conv t u) : Quantified u := by
  obtain ⟨k,b,old⟩ := h
  exact ⟨k,b,old.trans cv⟩

private theorem Quantified.sub (h : Quantified t) (s : Nat → Ty) : Quantified (t.subst s) := by
  obtain ⟨k,b,old⟩ := h
  exact ⟨k,_,Rigid.raw_sub old s⟩

private theorem Quantified.unshift (h : Quantified (t.rename Nat.succ)) : Quantified t := by
  simpa only [StateTransition.drop_rename] using h.sub (oneSub Rigid.unitTy)

/-- Lookup can introduce vacuous quantifiers and conversions. The other
possibility is that the declaration itself starts with a real quantifier. -/
private theorem lookup_covered (h : HasType d g m t) :
    ∀ i, m = .var i → ∀ p, g[i]? = some p → Covered p t ∨ Quantified p := by
  induction h with
  | var look _ =>
    intro i em p ep
    cases em
    obtain rfl := Option.some.inj (look.symm.trans ep)
    exact .inl (.same .refl)
  | lam => intro i e; cases e
  | app => intro i e; cases e
  | gen _ ih =>
    intro i e p ep
    rcases ih i e _ (Finite.map_getElem? (Ty.rename Nat.succ) ep) with inner | poly
    · exact .inl (.all inner .refl)
    · exact .inr poly.unshift
  | @inst _ _ _ k b a _ _ ih =>
    intro i e p ep
    rcases ih i e p ep with inner | poly
    · cases inner with
      | same cv => exact .inr ⟨_,_,cv.sym⟩
      | all body cv =>
        obtain ⟨rfl, same⟩ := all_parts cv
        have used := body.sub (oneSub a)
        rw [StateTransition.drop_rename] at used
        exact .inl (used.conv (LocalKinding.inst_congr same .refl))
    · exact .inr poly
  | conv _ cv _ ih =>
    intro i e p ep
    exact (ih i e p ep).imp (fun v => v.conv cv) id

private inductive Mode where
  | equal | domain | result

private def Restriction : Mode → Ty → Ty → Prop
  | .equal, a, b => Conv a b
  | .domain, a, _ => Quantified a
  | .result, _, b => Quantified b

private theorem Restriction.sub {mode : Mode} (h : Restriction mode a b) (s : Nat → Ty) :
    Restriction mode (a.subst s) (b.subst s) := by
  cases mode with
  | equal => exact Rigid.raw_sub h s
  | domain => exact Quantified.sub h s
  | result => exact Quantified.sub h s

private theorem Restriction.conv {mode : Mode} (h : Restriction mode a b)
    (ca : Conv a a') (cb : Conv b b') : Restriction mode a' b' := by
  cases mode with
  | equal => exact ca.sym.trans (Conv.trans h cb)
  | domain => exact Quantified.conv h ca
  | result => exact Quantified.conv h cb

/-- A fixed restriction holds below every outer quantifier. -/
private inductive Shape (mode : Mode) : Ty → Prop where
  | arr : Restriction mode a b → Conv (.arr a b) t → Shape mode t
  | all : Shape mode b → Conv (.all k b) t → Shape mode t

private theorem Shape.conv (h : Shape mode t) (cv : Conv t u) : Shape mode u := by
  cases h with
  | arr law old => exact .arr law (old.trans cv)
  | all body old => exact .all body (old.trans cv)

private theorem Shape.sub (h : Shape mode t) (s : Nat → Ty) : Shape mode (t.subst s) := by
  induction h generalizing s with
  | arr law cv => exact .arr (law.sub s) (Rigid.raw_sub cv s)
  | all _ cv ih => exact .all (ih (liftSub s)) (Rigid.raw_sub cv s)

private theorem Shape.inst (h : Shape mode (.all k b)) (a : Ty) : Shape mode (instantiate b a) := by
  cases h with
  | arr _ cv => exact (arrow_not_all cv).elim
  | all body cv =>
    obtain ⟨rfl, same⟩ := all_parts cv
    exact (body.sub (oneSub a)).conv (LocalKinding.inst_congr same .refl)

private theorem Shape.ends (h : Shape mode (.arr a b)) : Restriction mode a b := by
  cases h with
  | all _ cv => exact (arrow_not_all cv.sym).elim
  | arr law cv =>
    obtain ⟨_,l,r⟩ := convJoin cv
    obtain ⟨_,_,rfl,la,lb⟩ := TraceLowering.star_arrow l
    obtain ⟨_,_,e,ra,rb⟩ := TraceLowering.star_arrow r
    obtain ⟨rfl,rfl⟩ := Ty.arr.inj e
    exact law.conv ((starToConv la).trans (starToConv ra).sym)
      ((starToConv lb).trans (starToConv rb).sym)

/-- Classify the *declaration* before looking at its clients. -/
private theorem classify (h : HasType d g m t) : m = Term.identity → ∃ mode, Shape mode t := by
  induction h with
  | var => intro e; cases e
  | app => intro e; cases e
  | lam _ body _ =>
    intro e
    cases e
    rcases lookup_covered body 0 rfl _ rfl with view | poly
    · cases view with
      | same cv => exact ⟨.equal, .arr cv .refl⟩
      | all _ cv => exact ⟨.result, .arr ⟨_,_,cv⟩ .refl⟩
    · exact ⟨.domain, .arr poly .refl⟩
  | gen _ ih =>
    intro e
    obtain ⟨mode,body⟩ := ih e
    exact ⟨mode, .all body .refl⟩
  | inst _ _ ih =>
    intro e
    obtain ⟨mode,body⟩ := ih e
    exact ⟨mode,body.inst _⟩
  | conv _ cv _ ih =>
    intro e
    obtain ⟨mode,body⟩ := ih e
    exact ⟨mode,body.conv cv⟩

private theorem lookup_shape (h : HasType d g m t) :
    ∀ i, m = .var i → ∀ p, g[i]? = some p → Shape mode p → Shape mode t := by
  induction h with
  | var look _ =>
    intro i e p hp shape
    cases e
    obtain rfl := Option.some.inj (look.symm.trans hp)
    exact shape
  | lam => intro i e; cases e
  | app => intro i e; cases e
  | gen _ ih =>
    intro i e p hp shape
    have shifted : Shape mode (p.rename Nat.succ) := by
      rw [← ConversionNormal.substVarRename]
      exact shape.sub _
    exact .all (ih i e _ (Finite.map_getElem? _ hp) shifted) .refl
  | inst _ _ ih => exact fun i e p hp shape => (ih i e p hp shape).inst _
  | conv _ cv _ ih => exact fun i e p hp shape => (ih i e p hp shape).conv cv

private theorem atom_not_quantified : ¬ Quantified (.var x) := by
  rintro ⟨k,b,cv⟩
  exact ObserverPairs.all_disjoint .var cv

private theorem anchored (producer : HasType d g Term.identity p)
    (look₁ : g₁[i]? = some p) (call₁ : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x))) :
    Shape .equal p := by
  obtain ⟨mode,shape⟩ := classify producer rfl
  have first := (lookup_shape call₁ i rfl p look₁ shape).ends
  cases mode with
  | equal => exact shape
  | domain => exact (atom_not_quantified first).elim
  | result => exact (atom_not_quantified first).elim

/-- If one declaration of the raw identity serves any A → A with A a type
variable, every arrow served by that same declaration has convertible ends.
Each use may have its own context and Fω derivation. -/
theorem shared_endpoints (producer : HasType d g Term.identity p)
    (look₁ : g₁[i]? = some p) (call₁ : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x)))
    (look₂ : g₂[j]? = some p) (call₂ : HasType d₂ g₂ (.var j) (.arr a b)) : Conv a b :=
  (lookup_shape call₂ j rfl p look₂ (anchored producer look₁ call₁)).ends

/-- A single polymorphic-identity declaration admits only equal endpoints
up to conversion, even if its use has arbitrary Fω order. -/
theorem unit_endpoints (look : g[i]? = some Rigid.unitTy)
    (h : HasType d g (.var i) (.arr a b)) : Conv a b := by
  have shape : Shape .equal Rigid.unitTy := .all (.arr Conv.refl .refl) .refl
  exact (lookup_shape h i rfl _ look shape).ends

/-- Normalizing a type supplied by an equal-endpoint declaration leaves
a prefix of universals followed by two literally identical arrow endpoints. -/
private inductive NormalScheme : Ty → Prop where
  | arr (a : Ty) : NormalScheme (.arr a a)
  | all : NormalScheme b → NormalScheme (.all k b)

private theorem normal_scheme (h : Shape .equal s) (eq : Conv s t)
    (hn : ConversionNormal.BetaNormal t) : NormalScheme t := by
  induction h generalizing t with
  | arr law cv =>
    obtain ⟨_, l, r⟩ := convJoin (cv.trans eq)
    obtain rfl := ConversionNormal.normalStarEq hn r
    obtain ⟨_,_,rfl,left,right⟩ := TraceLowering.star_arrow l
    cases hn with
    | arr ha hb =>
      obtain rfl := ObserverPairs.same_normal ha hb
        ((starToConv left).sym.trans (Conv.trans law (starToConv right)))
      exact .arr _
  | all body cv ih =>
    obtain ⟨_, l, r⟩ := convJoin (cv.trans eq)
    obtain rfl := ConversionNormal.normalStarEq hn r
    obtain ⟨_,rfl,sub⟩ := TraceLowering.star_all l
    cases hn with
    | all hb => exact .all (ih (starToConv sub) hb)

private theorem NormalScheme.first (h : NormalScheme t) (kt : F1.HasKind d t .star)
    (look : g[i]? = some Rigid.unitTy) : F1.HasType d g (.var i) t := by
  induction h generalizing d g with
  | arr a =>
    cases kt with
    | arr ka _ =>
      have atU : F1.HasType d g (.var i) Rigid.unitTy :=
        .var look (.all (.arr (.var rfl) (.var rfl)))
      exact .inst atU ka
  | all _ ih =>
    cases kt with
    | all kb => exact .gen (ih kb (Finite.map_getElem? (Ty.rename Nat.succ) look))

private theorem NormalScheme.trace (h : NormalScheme t) (kt : HasKind d t .star)
    (look : g[i]? = some Rigid.unitTy) : ∃ tr : Trace d g (.var i) t, firstOnly tr = true := by
  induction h generalizing d g with
  | arr a =>
    cases kt with
    | arr ka _ =>
      let atU : Trace d g (.var i) Rigid.unitTy :=
        .var look (.all (.arr (.var rfl) (.var rfl)))
      exact ⟨.inst atU ka, rfl⟩
  | all _ ih =>
    cases kt with
    | all kb =>
      obtain ⟨tr,ok⟩ := ih kb (Finite.map_getElem? (Ty.rename Nat.succ) look)
      exact ⟨.gen tr,ok⟩

private theorem realize_first (shape : Shape .equal t) (kt : F1.HasKind d t .star)
    (look : g[i]? = some Rigid.unitTy) : F1.HasType d g (.var i) t := by
  let out := ConversionKeys.key (F1.Embedding.hasKind_embed kt)
  have cv := ConversionReflection.key_in_f1 kt
  have scheme := normal_scheme shape out.property.2 out.property.1
  exact .conv (scheme.first (F1.conv_wellKinded cv).2 look) cv.sym kt

private theorem realize_trace (shape : Shape .equal t) (kt : HasKind d t .star)
    (look : g[i]? = some Rigid.unitTy) : ∃ tr : Trace d g (.var i) t, firstOnly tr = true := by
  let out := ConversionKeys.key kt
  have scheme := normal_scheme shape out.property.2 out.property.1
  obtain ⟨tr,ok⟩ := scheme.trace (LocalKinding.key_kind kt) look
  exact ⟨.conv tr out.property.2.sym kt,ok⟩

/-- A certificate that the type of a shared identity variable can be replayed
from U. An observed atomic endofunction use is sufficient to obtain it. -/
def Anchor (p : Ty) : Prop := Shape .equal p

theorem of_atomic_use (producer : HasType d g Term.identity p) (look : g₁[i]? = some p)
    (use : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x))) : Anchor p :=
  anchored producer look use

theorem Anchor.shift (cert : Anchor p) : Anchor (p.rename Nat.succ) := by
  rw [← ConversionNormal.substVarRename]
  exact Shape.sub cert _

/-- Every marked lookup has a replacement trace at the exact original type.
Only proper-kind instantiation is needed to realize the normalized arrow. -/
theorem Anchor.trace_lookup (cert : Anchor p) (fromP : g[j]? = some p)
    (use : HasType d g (.var j) t) (fromU : out[z]? = some Rigid.unitTy) :
    ∃ tr : Trace d out (.var z) t, firstOnly tr = true :=
  realize_trace (lookup_shape use j rfl p fromP cert) (LocalKinding.proper use) fromU

/-- In any Fω consumer of P, U can replace its declaration while preserving
the raw term, the exact result and every other declaration. -/
theorem Anchor.consumer (cert : Anchor p) (h : HasType d (p :: g) m t) :
    HasType d (Rigid.unitTy :: g) m t := by
  let R := fun (_ : List Kind) (new old : Ty) => new = old ∨ new = Rigid.unitTy ∧ Anchor old
  apply SingleObservation.retype_lookups (R := R) (fun _ _ => Or.inl rfl) _ _ h
  · intro i a look
    cases i with
    | zero => cases look; exact ⟨_,rfl,Or.inr ⟨rfl,cert⟩⟩
    | succ i => exact ⟨_,look,Or.inl rfl⟩
  · intro d new old g i rel look kind
    rcases rel with rfl | ⟨rfl,shape⟩
    · exact .var look kind
    · obtain ⟨tr,_⟩ := realize_trace shape kind look
      exact tr.typing
  · intro d new old rel k
    rcases rel with rfl | ⟨rfl,shape⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,shape.shift⟩

/-- An atomic endofunction use fixes a single replacement U. All other
lookups at first-order-well-kinded results can be replayed at the exact type.
The source kind context and its derivation can still use arbitrary orders. -/
theorem first_lookup (producer : HasType dp gp Term.identity p)
    (hasP : g₁[i]? = some p) (atom : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x)))
    (fromP : g₂[j]? = some p) (use : HasType d₂ g₂ (.var j) t)
    (kt : F1.HasKind d t .star) (fromU : out[z]? = some Rigid.unitTy) :
    F1.HasType d out (.var z) t :=
  realize_first (lookup_shape use j rfl p fromP (anchored producer hasP atom)) kt fromU

/-- No declaration inhabited by the identity can serve both of these demands.
The raw identity inhabits each demanded arrow separately. -/
theorem no_common (producer : HasType d g Term.identity p)
    (look₁ : g₁[i]? = some p) (call₁ : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x)))
    (look₂ : g₂[j]? = some p) :
    ¬ HasType d₂ g₂ (.var j) (.arr Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy)) := by
  intro call₂
  exact arrow_not_all (shared_endpoints producer look₁ call₁ look₂ call₂).sym

private def normalTest : Ty → Bool
  | .all _ b => normalTest b
  | .arr a b => decide (a = b)
  | _ => false

private theorem normalTest_iff (t : Ty) : normalTest t = true ↔ NormalScheme t := by
  induction t with
  | all k b ih =>
    constructor
    · exact fun ok => .all (ih.mp ok)
    · intro h
      cases h with | all v => exact ih.mpr v
  | arr a b _ _ =>
    constructor
    · intro ok
      have eq : a = b := of_decide_eq_true ok
      cases eq
      exact .arr _
    · intro h
      cases h
      simp [normalTest]
  | var | abs | app => constructor <;> intro h <;> cases h

private theorem NormalScheme.shape (n : NormalScheme t) : Shape .equal t := by
  induction n with
  | arr => exact .arr Conv.refl .refl
  | all _ ih => exact .all ih .refl

/-- Decide whether a lookup from U can supply this exact declaration. -/
def accepts (kp : HasKind d p .star) : Bool := normalTest (ConversionKeys.key kp).val

theorem accepts_iff_anchor (kp : HasKind d p .star) : accepts kp = true ↔ Anchor p := by
  let n := ConversionKeys.key kp
  constructor
  · intro ok
    exact ((normalTest_iff n.val).mp ok).shape.conv n.property.2.sym
  · intro h
    exact (normalTest_iff n.val).mpr (normal_scheme h n.property.2 n.property.1)

/-- Exactness is against the unrestricted lookup judgment in any context
with U at the selected index. No prior atomic use is required. -/
theorem accepts_iff_lookup (kp : HasKind d p .star) (fromU : g[i]? = some Rigid.unitTy) :
    accepts kp = true ↔ HasType d g (.var i) p := by
  rw [accepts_iff_anchor kp]
  constructor
  · intro cert
    obtain ⟨tr,_⟩ := realize_trace cert kp fromU
    exact tr.typing
  · intro h
    exact lookup_shape h i rfl _ fromU
      (show Shape .equal Rigid.unitTy from .all (.arr Conv.refl .refl) .refl)

/-- At a first-order-well-kinded target, the same test decides exact F₁ lookup. -/
theorem accepts_iff_first_lookup (kp : F1.HasKind d p .star)
    (fromU : g[i]? = some Rigid.unitTy) :
    accepts (F1.Embedding.hasKind_embed kp) = true ↔ F1.HasType d g (.var i) p := by
  constructor
  · intro ok
    exact realize_first ((accepts_iff_anchor _).mp ok) kp fromU
  · intro h
    exact (accepts_iff_lookup _ fromU).mpr (F1.Embedding.hasType_embed h)

/-- U→U already passes although a variable given just this type cannot
supply an endofunction at a type variable. The atomic sufficient test is
therefore strictly weaker than the decision procedure. -/
theorem accepted_without_atomic_use (look : g[i]? = some (.arr Rigid.unitTy Rigid.unitTy)) :
    (∃ kp : HasKind [] (.arr Rigid.unitTy Rigid.unitTy) .star, accepts kp = true) ∧
    ¬ HasType d g (.var i) (.arr (.var x) (.var x)) := by
  have ku : HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  refine ⟨⟨.arr ku ku, (accepts_iff_anchor _).mpr (Shape.arr Conv.refl .refl)⟩, ?_⟩
  intro use
  rcases lookup_covered use i rfl _ look with view | poly
  · cases view with
    | same cv =>
      obtain ⟨a,b,e,_,_,left,_⟩ := ObserverPairs.arrow_parts (.arr .var .var) cv
      cases e
      exact ObserverPairs.all_disjoint .var left
    | all _ cv => exact arrow_not_all cv.sym
  · obtain ⟨_,_,cv⟩ := poly
    exact arrow_not_all cv.sym

/-- The asymmetric inhabited arrow fails the test in every kind context. -/
theorem rejects_asymmetric (kp : HasKind d (.arr Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy)) .star) :
    accepts kp = false := by
  cases ok : accepts kp with
  | false => rfl
  | true =>
    have use := (accepts_iff_lookup (g := [Rigid.unitTy]) (i := 0) kp rfl).mp ok
    exact False.elim (arrow_not_all (unit_endpoints (by rfl) use).sym)

end FrontierResearch.Lowering.IdentitySchemes
