import FrontierResearch.Lowering.NormalProducer

/-! One declaration for the identity must keep one restriction on the outer
arrow at every use, even if the declaration quantifies over higher kinds. -/
namespace FrontierResearch.Lowering.IdentitySchemes

open Problem5 Problem5.Omega ConversionCore NormalSpine NormalInversion
open FiniteClients (oneSub)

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

/-- If one declaration of the raw identity serves any A → A with A a type
variable, every arrow served by that same declaration has convertible ends.
Each use may have its own context and Fω derivation. -/
theorem shared_endpoints (producer : HasType d g Term.identity p)
    (look₁ : g₁[i]? = some p) (call₁ : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x)))
    (look₂ : g₂[j]? = some p) (call₂ : HasType d₂ g₂ (.var j) (.arr a b)) : Conv a b := by
  obtain ⟨mode,shape⟩ := classify producer rfl
  have first := (lookup_shape call₁ i rfl p look₁ shape).ends
  have second := (lookup_shape call₂ j rfl p look₂ shape).ends
  cases mode with
  | equal => exact second
  | domain => exact (atom_not_quantified first).elim
  | result => exact (atom_not_quantified first).elim

/-- A single polymorphic-identity declaration admits only equal endpoints
up to conversion, even if its use has arbitrary Fω order. -/
theorem unit_endpoints (look : g[i]? = some Rigid.unitTy)
    (h : HasType d g (.var i) (.arr a b)) : Conv a b := by
  have shape : Shape .equal Rigid.unitTy := .all (.arr Conv.refl .refl) .refl
  exact (lookup_shape h i rfl _ look shape).ends

/-- No declaration inhabited by the identity can serve both of these demands.
The raw identity inhabits each demanded arrow separately. -/
theorem no_common (producer : HasType d g Term.identity p)
    (look₁ : g₁[i]? = some p) (call₁ : HasType d₁ g₁ (.var i) (.arr (.var x) (.var x)))
    (look₂ : g₂[j]? = some p) :
    ¬ HasType d₂ g₂ (.var j) (.arr Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy)) := by
  intro call₂
  exact arrow_not_all (shared_endpoints producer look₁ call₁ look₂ call₂).sym

end FrontierResearch.Lowering.IdentitySchemes
