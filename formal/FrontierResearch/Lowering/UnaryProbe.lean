import FrontierResearch.Lowering.LocalKinding
import FrontierResearch.Lowering.TraceLowering
import FrontierResearch.Lowering.FiniteCore

/-! The proper code ∀X.G X records how a unary constructor acts at one fresh
type. It identifies exactly the β-classes in a proper-only ambient context.
An open unary variable gives an η counterexample, and a closed constructor
cannot in general evaluate even the codes of two different constant inputs. -/
namespace FrontierResearch.Lowering.UnaryProbe

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys LocalKinding

def probe (g : Ty) := Ty.app (g.rename Nat.succ) (.var 0)
def code (g : Ty) := Ty.all .star (probe g)

def ProperOnly (d : List Kind) := ∀ {i : Nat} {k : Kind}, d[i]? = some k → k = Kind.star

theorem probe_kind (h : HasKind d g Finite.unaryKind) : HasKind (.star :: d) (probe g) .star :=
  .app (ProducersSyntax.omega_rename (r := Nat.succ) h (fun {_ _} hv => hv)) (.var rfl)

theorem code_kind (h : HasKind d g Finite.unaryKind) : HasKind d (code g) .star := .all (probe_kind h)

theorem probe_congr (h : Conv f g) : Conv (probe f) (probe g) := .app (convRename h Nat.succ) .refl

private theorem probe_abs (b : Ty) : Conv (probe (.abs k b)) b := by
  have eq : instantiate (b.rename (upRen Nat.succ)) (.var 0) = b := by
    unfold instantiate
    rw [tySR]
    apply Eq.trans _ (tyIdentity b)
    apply congrArg (Ty.subst · b)
    funext i
    cases i <;> rfl
  have beta : Conv (probe (.abs k b)) (instantiate (b.rename (upRen Nat.succ)) (.var 0)) := .beta
  rwa [eq] at beta

private theorem function_head (hd : ProperOnly d) (hk : HasKind d t (.arr q k)) (hn : BetaNormal t) :
    ∃ b, t = .abs q b := by
  induction t generalizing q k with
  | var i => cases hk with | var look => cases hd look
  | abs _ b _ => cases hk; exact ⟨b,rfl⟩
  | arr | all => cases hk
  | app f a ih _ =>
    cases hk with
    | app hf _ =>
      cases hn with
      | app nf _ no =>
        obtain ⟨b,hit⟩ := ih hf nf
        exact False.elim (no _ b hit)

private theorem expanded (hd : ProperOnly d) (h : HasKind d g Finite.unaryKind) :
    Conv g (.abs .star (probe g)) := by
  obtain ⟨b,hb⟩ := function_head hd (key_kind h) (key h).property.1
  have initial : Conv g (.abs .star b) := hb ▸ (key h).property.2
  exact initial.trans (.abs ((probe_congr initial).trans (probe_abs b)).sym)

/-- A single fresh-variable probe detects every β-distinction between
closed unary constructors, or in a context containing only proper variables.
There is no monomorphism restriction on the constructors themselves. -/
theorem code_iff (hd : ProperOnly d) (hf : HasKind d f Finite.unaryKind) (hg : HasKind d g Finite.unaryKind) :
    Conv (code f) (code g) ↔ Conv f g := by
  constructor
  · intro c
    have keys := (key_eq_iff (code_kind hf) (code_kind hg)).mpr c
    change (key (.all (probe_kind hf))).val = (key (.all (probe_kind hg))).val at keys
    rw [key_all (probe_kind hf), key_all (probe_kind hg)] at keys
    have body := (key_eq_iff (probe_kind hf) (probe_kind hg)).mp (Ty.all.inj keys).2
    exact (expanded hd hf).trans ((Conv.abs body).trans (expanded hd hg).sym)
  · intro c
    exact .all (probe_congr c)

private theorem closedCtx : ProperOnly [] := by intro i k h; simp at h

theorem closed_code_iff (hf : HasKind [] f Finite.unaryKind) (hg : HasKind [] g Finite.unaryKind) :
    Conv (code f) (code g) ↔ Conv f g := code_iff closedCtx hf hg

private abbrev g := Ty.var 0
private abbrev eta := Ty.abs .star (.app (.var 1) (.var 0))

theorem open_eta :
    HasKind [Finite.unaryKind] g Finite.unaryKind ∧ HasKind [Finite.unaryKind] eta Finite.unaryKind ∧
    (∀ a, Conv (.app g a) (.app eta a)) ∧ Conv (code g) (code eta) ∧ ¬ Conv g eta := by
  refine ⟨.var rfl, .abs (.app (.var rfl) (.var rfl)), fun a => (Conv.beta (k := .star) (b := .app (.var 1) (.var 0)) (a := a)).sym,
    .all (probe_abs _).sym, ?_⟩
  intro c
  obtain ⟨z,l,r⟩ := convJoin c
  have h1 := normalStarEq (BetaNormal.var (n := 0)) l
  have h2 := normalStarEq ((isNormal_iff eta).mp rfl) r
  cases h1.symm.trans h2

/-- A closed higher-order constructor can retain this syntactic distinction by
returning a fresh higher-order universal, even though every direct probe agrees. -/
theorem open_high_observer :
    ∃ h, HasKind [] h Finite.highKind ∧ ¬ Conv (.app h g) (.app h eta) := by
  let h := Ty.abs Finite.unaryKind (.all Finite.highKind (.app (.var 0) (.var 1)))
  let left := Ty.all Finite.highKind (.app (.var 0) (.var 1))
  let right := Ty.all Finite.highKind (.app (.var 0) (.abs .star (.app (.var 2) (.var 0))))
  have cl : Conv (.app h g) left := .beta
  have cr : Conv (.app h eta) right := .beta
  refine ⟨h,.abs (.all (.app (.var rfl) (.var rfl))),?_⟩
  intro bad
  obtain ⟨z,l,r⟩ := convJoin (cl.sym.trans (bad.trans cr))
  have hl := normalStarEq ((isNormal_iff left).mp rfl) l
  have hr := normalStarEq ((isNormal_iff right).mp rfl) r
  have ne : left ≠ right := by dsimp only [left, right]; decide
  exact ne (hl.symm.trans hr)

private abbrev U := Rigid.unitTy
private abbrev W := Ty.arr U U
private abbrev constU := Ty.abs .star U
private abbrev constW := Ty.abs .star W

private theorem arrow_ne_all : ¬ Conv (.arr u v) (.all k w) := by
  intro h
  obtain ⟨z,l,r⟩ := convJoin h
  obtain ⟨a,b,eq,_,_⟩ := TraceLowering.star_arrow l
  obtain ⟨t,same,_⟩ := TraceLowering.star_all r
  cases eq.symm.trans same

private theorem oneProper : ProperOnly [.star] := by
  intro i k h
  cases i with
  | zero => exact (Option.some.inj h).symm
  | succ i => simp at h

private theorem proper_head (hk : HasKind [.star] t .star) (hn : BetaNormal t) :
    t = .var 0 ∨ (∃ a b, t = .arr a b) ∨ (∃ k b, t = .all k b) := by
  cases t with
  | var i =>
    cases hk with
    | var look =>
      cases i with
      | zero => exact .inl rfl
      | succ i => simp at look
  | arr a b => exact .inr (.inl ⟨a,b,rfl⟩)
  | all k b => exact .inr (.inr ⟨k,b,rfl⟩)
  | abs => cases hk
  | app f a =>
    cases hk with
    | app hf _ =>
      cases hn with
      | app nf _ no =>
        obtain ⟨b,hit⟩ := function_head oneProper hf nf
        exact False.elim (no _ b hit)

/-- A decoder would have to turn the two proper codes into their values at U.
No closed Fω constructor D : ★→★ can do this even at the two displayed
closed constant unary inputs. This also excludes every closed F₁ decoder. -/
theorem no_decoder :
    ¬ ∃ D, HasKind [] D Finite.unaryKind ∧
      Conv (.app D (code constU)) (.app constU U) ∧
      Conv (.app D (code constW)) (.app constW U) := by
  rintro ⟨D,hd,atU,atW⟩
  obtain ⟨b,eq⟩ := function_head closedCtx (key_kind hd) (key hd).property.1
  have fn : Conv D (.abs .star b) := eq ▸ (key hd).property.2
  have hk : HasKind [.star] b .star := by
    have kb := key_kind hd
    rw [eq] at kb
    cases kb
    assumption
  have hn : BetaNormal b := by
    have nb := (key hd).property.1
    rw [eq] at nb
    cases nb
    assumption
  have reduce {v w o : Ty} (hc : Conv (code v) w) (out : Conv (.app v U) o)
      (law : Conv (.app D (code v)) (.app v U)) : Conv (instantiate b w) o :=
    (Conv.beta (k := .star)).sym.trans ((Conv.app fn.sym hc.sym).trans (law.trans out))
  have lu : Conv (instantiate b (.all .star U)) U :=
    reduce (.all (probe_abs U)) Conv.beta atU
  have lw : Conv (instantiate b (.all .star W)) W :=
    reduce (.all (probe_abs W)) Conv.beta atW
  rcases proper_head hk hn with rfl | ⟨a,b,rfl⟩ | ⟨k,a,rfl⟩
  · exact arrow_ne_all lw.sym
  · exact arrow_ne_all lu
  · exact arrow_ne_all lw.sym

theorem no_first_order_decoder :
    ¬ ∃ D, F1.HasKind [] D Finite.unaryKind ∧
      F1.Conv [] .star (.app D (code constU)) (.app constU U) ∧
      F1.Conv [] .star (.app D (code constW)) (.app constW U) := by
  rintro ⟨D,k,h₁,h₂⟩
  exact no_decoder ⟨D,F1.Embedding.hasKind_embed k,F1.Embedding.conv_embed h₁,F1.Embedding.conv_embed h₂⟩

end FrontierResearch.Lowering.UnaryProbe
