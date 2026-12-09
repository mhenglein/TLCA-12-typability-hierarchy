import FrontierResearch.Lowering.NormalSpine
import FrontierResearch.Lowering.FiniteProducer
import FrontierResearch.Lowering.SingleRedex

/-! Ordinary arrow results are conservative on β-normal raw subjects.
Only the three simply typed term rules remain after opening the quantifiers. -/
namespace FrontierResearch.Lowering.NormalProducer

open Problem5 Problem5.Omega ObserverPairs NormalSpine SingleRedex

/-- A derivation with only the three simply typed term rules. Its domain
and variable kinding evidence is first order. -/
inductive Simple (d : List Kind) : List Ty → Term → Ty → Prop where
  | var : Γ[i]? = some a → Ordinary a → F1.HasKind d a .star → Simple d Γ (.var i) a
  | lam : Ordinary a → F1.HasKind d a .star → Simple d (a :: Γ) b t → Simple d Γ (.lam b) (.arr a t)
  | app : Simple d Γ f (.arr a b) → Simple d Γ u a → Simple d Γ (.app f u) b

theorem Simple.first (h : Simple d Γ m a) : F1.HasType d Γ m a := by
  induction h with
  | var l _ k => exact .var l k
  | lam _ k _ ih => exact .lam k ih
  | app _ _ f u => exact .app f u

/-- Every subderivation of this three-rule system concludes at an ordinary type. -/
theorem Simple.result_ordinary (h : Simple d Γ m a) : Ordinary a := by
  induction h with
  | var _ o _ => exact o
  | lam o _ _ ih => exact .arr o ih
  | app _ _ f _ => cases f with | arr _ out => exact out

private theorem first_kind (o : Ordinary t) (h : HasKind d t .star) : F1.HasKind d t .star := by
  induction o with
  | var => cases h with | var l => exact .var l
  | arr _ _ l r => cases h with | arr a b => exact .arr (l a) (r b)

private theorem neutral_head (m : Term) (normal : redexes m = 0) (h : ∀ b, m ≠ .lam b) : Neutral m := by
  induction m with
  | var => exact .var
  | lam b => exact (h b rfl).elim
  | app f u ih _ =>
    simp only [redexes] at normal
    apply Neutral.app (ih (by omega) ?_)
    rintro b rfl
    change 1 + redexes (.lam b) + redexes u = 0 at normal
    omega

private def Check (m : Term) := ∀ {d g Γ t}, OrdinaryCtx Γ → ProperCtx d Γ → Align g Γ →
  HasType d g m t → Ordinary t → Simple d Γ m t

private def Read (m : Term) := ∀ {d g Γ t}, OrdinaryCtx Γ → ProperCtx d Γ → Align g Γ →
  Spine d g Γ m t → Simple d Γ m t

private theorem check_neutral (hn : Neutral m) (read : Read m) : Check m := by
  intro d g Γ t o k align ht ot
  obtain ⟨a,sp,reach⟩ := expose ht hn o k align
  exact reach.exact_type (sp.ordinary o) ot ▸ read o k align sp

private theorem normal_read (m : Term) (hn : redexes m = 0) : Check m ∧ Read m := by
  induction m with
  | var i =>
    have read : Read (.var i) := by
      intro d g Γ t o k _ sp
      cases sp with
      | var look =>
        have ot := o _ (List.mem_of_getElem? look)
        exact .var look ot (first_kind ot (k _ (List.mem_of_getElem? look)))
    exact ⟨check_neutral .var read,read⟩
  | lam b ih =>
    constructor
    · intro d g Γ t o k align ht ot
      obtain ⟨a,c,x,y,rfl,oa,oc,body,dom,cod⟩ := NormalInversion.ordinary_lambda ht ot
      have hk := LocalKinding.proper ht
      cases hk with
      | arr ka kc =>
        apply Simple.lam oa (first_kind oa ka)
        apply (ih hn).1 (g := x :: g) (Γ := a :: Γ) _ _ _ (.conv body cod kc) oc
        · intro v mem
          rcases List.mem_cons.mp mem with rfl | more
          · exact oa
          · exact o _ more
        · intro v mem
          rcases List.mem_cons.mp mem with rfl | more
          · exact ka
          · exact k _ more
        · intro i t look
          cases i with
          | zero => cases look; exact ⟨_,rfl,dom.sym⟩
          | succ i =>
            obtain ⟨v,h,cv⟩ := align look
            exact ⟨v, h, cv⟩
    · intro d g Γ t _ _ _ sp
      cases sp
  | app f u ihf ihu =>
    have parts := hn
    simp only [redexes] at parts
    have read : Read (.app f u) := by
      intro d g Γ t o k align sp
      cases sp with
      | app fn arg =>
        have oa := fn.ordinary o
        cases oa with
        | arr dom _ =>
          exact .app ((ihf (by omega)).2 o k align fn) ((ihu (by omega)).1 o k align arg dom)
    exact ⟨check_neutral (neutral_head _ hn (by intro b eq; cases eq)) read, read⟩

/-- In a context of ordinary declarations, an arbitrary Fω proof of a
normal subject at an ordinary type yields a simply typed derivation. -/
theorem ordinary (hn : redexes m = 0) (og : OrdinaryCtx g) (kg : ProperCtx d g)
    (ht : HasType d g m t) (ot : Ordinary t) : Simple d g m t :=
  (normal_read m hn).1 og kg (fun look => ⟨_,look,.refl⟩) ht ot

/-- For a normal subject the two systems agree at the exact prenex
arrow type. The forward proof opens and then restores its quantifiers. -/
theorem independent_iff (hn : redexes m = 0) (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star) :
    HasType [] [] m (SchemeObservation.independent n e) ↔
      F1.HasType [] [] m (SchemeObservation.independent n e) := by
  constructor
  · intro h
    have opened := SchemeObservation.open_independent oe he h
    have simple := ordinary hn (by simp [OrdinaryCtx]) (by simp [ProperCtx]) opened oe
    exact Producers.generalize_many (g := []) (d := []) n (by simpa using simple.first)
  · exact F1.Embedding.hasType_embed

/-- A finite producer in normal form lowers to F₁ at its exact
independent output scheme. The source proof may use arbitrary kinds. -/
theorem lower_producer {g : Fin n → Ty} (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, MonomorphicObservation.ForallFree (g i))
    (separate : ∀ i j, Conv (g i) (g j) → i = j)
    (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star) (hn : redexes m = 0) :
    HasType [] [] m (SchemeObservation.source g e) ↔
      F1.HasType [] [] m (SchemeObservation.independent n e) :=
  (FiniteProducer.closed_iff hk mono separate oe he).trans (independent_iff hn oe he)

private abbrev atom := Ty.var 0
private abbrev fn := Ty.arr atom atom

/-- The source proof generalizes and instantiates a high kind at the
function head. The simple derivation types the two original uses of f. -/
theorem twice_control :
    Simple [.star] [atom,fn] (.app (.var 1) (.app (.var 1) (.var 0))) atom := by
  have f : HasType [.star] [atom,fn] (.var 1) fn := .var rfl (.arr (.var rfl) (.var rfl))
  have lifted := PointwiseSource.under_binder f Finite.highKind
  have poly := HasType.gen (g := [atom,fn]) lifted
  have operator : HasKind [.star] (.abs Finite.unaryKind Rigid.unitTy) Finite.highKind :=
    .abs (.all (.arr (.var rfl) (.var rfl)))
  have used : HasType [.star] [atom,fn] (.var 1) fn := .inst poly operator
  have raw := HasType.app used (HasType.app used (HasType.var (i := 0) rfl (HasKind.var rfl)))
  apply ordinary rfl _ _ raw .var
  · intro t member
    rcases List.mem_cons.mp member with rfl | rest
    · exact .var
    · obtain rfl := List.mem_singleton.mp rest
      exact .arr .var .var
  · intro t member
    rcases List.mem_cons.mp member with rfl | rest
    · exact .var rfl
    · obtain rfl := List.mem_singleton.mp rest
      exact .arr (.var rfl) (.var rfl)

private abbrev Atomic (Γ : List Ty) := ∀ t ∈ Γ, ∃ i, t = Ty.var i

private theorem variable_head (h : Simple d Γ m t) (n : Neutral m) (atoms : Atomic Γ) :
    ∃ i, m = .var i ∧ Γ[i]? = some t := by
  induction h with
  | var l _ _ => exact ⟨_,rfl,l⟩
  | lam => cases n
  | app _ _ ih _ =>
    cases n with
    | app nf =>
      obtain ⟨_,_,look⟩ := ih nf atoms
      obtain ⟨_,bad⟩ := atoms _ (List.mem_of_getElem? look)
      cases bad

private theorem need_lambda (h : Simple d Γ m (.arr a b)) (hn : redexes m = 0) (atoms : Atomic Γ) :
    ∃ u, m = .lam u := by
  cases m with
  | lam u => exact ⟨_,rfl⟩
  | var i =>
    obtain ⟨_,_,look⟩ := variable_head h .var atoms
    obtain ⟨_,bad⟩ := atoms _ (List.mem_of_getElem? look)
    cases bad
  | app f u =>
    obtain ⟨_,bad,_⟩ := variable_head h (neutral_head _ hn (by intro b eq; cases eq)) atoms
    cases bad

/-- At W the only closed β-normal Fω inhabitant is the first projection.
In particular its second binder is unused. -/
theorem normal_at_W (h : HasType [] [] m ObserverVariable.W) (hn : redexes m = 0) :
    m = ObserverVariable.K := by
  let e := Ty.arr (.var 1) (.arr (.var 0) (.var 1))
  have oe : Ordinary e := .arr .var (.arr .var .var)
  have he : HasKind (List.replicate 2 .star) e .star := .arr (.var rfl) (.arr (.var rfl) (.var rfl))
  have opened := SchemeObservation.open_independent oe he h
  have simple := ordinary hn (by simp [OrdinaryCtx]) (by simp [ProperCtx]) opened oe
  change Simple _ [] m (.arr (.var 1) (.arr (.var 0) (.var 1))) at simple
  obtain ⟨b,rfl⟩ := need_lambda simple hn (by simp [Atomic])
  cases simple with
  | lam _ _ sb =>
    have one : Atomic [Ty.var 1] := by simp [Atomic]
    obtain ⟨u,rfl⟩ := need_lambda sb hn one
    cases sb with
    | lam _ _ su =>
      have two : Atomic [Ty.var 0, Ty.var 1] := by simp [Atomic]
      have neutral : Neutral u := neutral_head u hn (by rintro v rfl; cases su)
      obtain ⟨i,rfl,look⟩ := variable_head su neutral two
      cases i with
      | zero => cases look
      | succ i => cases i with
        | zero => rfl
        | succ i => simp at look

/-- At the polymorphic identity type, the only closed beta-normal Fω
inhabitant is the identity itself. -/
theorem normal_at_identity (h : HasType [] [] m Rigid.unitTy) (hn : redexes m = 0) :
    m = Term.identity := by
  let e := Ty.arr (.var 0) (.var 0)
  have oe : Ordinary e := .arr .var .var
  have he : HasKind (List.replicate 1 .star) e .star := .arr (.var rfl) (.var rfl)
  have opened := SchemeObservation.open_independent oe he h
  have simple := ordinary hn (by simp [OrdinaryCtx]) (by simp [ProperCtx]) opened oe
  change Simple _ [] m (.arr (.var 0) (.var 0)) at simple
  obtain ⟨b,rfl⟩ := need_lambda simple hn (by simp [Atomic])
  cases simple with
  | lam _ _ body =>
    have neutral : Neutral b := neutral_head b hn (by rintro v rfl; cases body)
    have atoms : Atomic [Ty.var 0] := by simp [Atomic]
    obtain ⟨i,rfl,look⟩ := variable_head body neutral atoms
    cases i with
    | zero => rfl
    | succ i => simp at look

end FrontierResearch.Lowering.NormalProducer
