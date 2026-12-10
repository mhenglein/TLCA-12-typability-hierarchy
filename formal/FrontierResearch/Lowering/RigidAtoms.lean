import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.SchemeObservation
import FrontierResearch.Lowering.LocalColumns
import FrontierResearch.Lowering.SpliceOmega

/-! Normal lowering with a finite family of rigid source atoms.

This module is deliberately separate from `NormalSpine`.  The latter treats
ordinary source declarations as literal arrow trees.  Here a source variable
may instead be a β-normal variable-headed proper type.  The substitution is
still injective on ordinary arrow trees, so the same spine argument can be
decoded back to the symbols `X₀, …, Xₙ₋₁`. -/
namespace FrontierResearch.Lowering.RigidAtoms

open Problem5 Problem5.Omega ObserverPairs NormalProducer NormalSpine SingleRedex
open ConversionCore ConversionNormal TraceLowering LocalColumns
open FiniteClients (prefixSub)

abbrev targetKinds (n : Nat) : List Kind := List.replicate n .star

abbrev substitute (v : Fin n → Ty) : Nat → Ty := LocalColumns.atIndex v

private theorem bound_of_slot {n i : Nat}
    (h : (List.replicate n Kind.star)[i]? = some Kind.star) : i < n := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa using hi

private theorem slot_value (v : Fin n → Ty) {i : Nat}
    (h : (List.replicate n Kind.star)[i]? = some Kind.star) :
    substitute v i = v ⟨i, bound_of_slot h⟩ := by
  exact LocalColumns.atIndex_eq v ⟨i, bound_of_slot h⟩

private theorem subst_var_value (v : Fin n → Ty) {i : Nat}
    (h : (List.replicate n Kind.star)[i]? = some Kind.star) :
    (Ty.var i).subst (substitute v) = v ⟨i, bound_of_slot h⟩ := by
  change substitute v i = _
  exact slot_value v h

private theorem kind_var_lookup {d : List Kind} {i : Nat}
    (h : HasKind d (.var i) .star) : d[i]? = some .star := by
  cases h with
  | var look => exact look

private theorem head_normal {t : Ty} (h : HeadNeutral t) : BetaNormal t := by
  induction h with
  | var => exact .var
  | app hf ha ih => exact .app ih ha (headNeutralNotAbs hf)

private theorem head_rename {t : Ty} (h : HeadNeutral t) (r : Nat → Nat) :
    HeadNeutral (t.rename r) := by
  induction h generalizing r with
  | var => exact .var
  | app hf ha ih => exact .app (ih r) (ConversionNormal.normalRename ha r)

private theorem head_ne_arr {t : Ty} (h : HeadNeutral t) :
    ∀ a b, t ≠ .arr a b := by
  induction h with
  | var => intro a b eq; cases eq
  | app _ ih => intro a b eq; cases eq

private theorem head_ne_all {t : Ty} (h : HeadNeutral t) :
    ∀ k b, t ≠ .all k b := by
  induction h with
  | var => intro k b eq; cases eq
  | app _ ih => intro k b eq; cases eq

/-! An ordinary type remains β-normal and has no outer universal after
substituting rigid, β-normal, variable-headed atoms. -/

theorem image_normal (v : Fin n → Ty) (normal : ∀ i, BetaNormal (v i))
    (ordinary : ObserverPairs.Ordinary a) (kind : HasKind (targetKinds n) a .star) :
    BetaNormal (a.subst (substitute v)) := by
  induction ordinary with
  | var =>
    cases kind with
    | var look =>
      change BetaNormal (substitute v _)
      rw [slot_value v look]
      exact normal ⟨_, bound_of_slot look⟩
  | arr _ _ left right =>
    cases kind with
    | arr ka kb => exact .arr (left ka) (right kb)

theorem image_head_neutral (v : Fin n → Ty)
    (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a) (kind : HasKind (targetKinds n) a .star) :
    HeadNeutral (a.subst (substitute v)) ∨ ∃ x y, a.subst (substitute v) = .arr x y := by
  induction ordinary with
  | var =>
    cases kind with
    | var look =>
      left
      change HeadNeutral (substitute v _)
      rw [slot_value v look]
      exact head ⟨_, bound_of_slot look⟩
  | arr _ _ left right =>
    cases kind with
    | arr ka kb => exact Or.inr ⟨_, _, rfl⟩

theorem image_not_all (v : Fin n → Ty) (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a) (kind : HasKind (targetKinds n) a .star) :
    ∀ q b, a.subst (substitute v) ≠ .all q b := by
  induction ordinary with
  | var =>
    cases kind with
    | var look =>
      intro q b eq
      have hv := head ⟨_, bound_of_slot look⟩
      change substitute v _ = .all q b at eq
      rw [slot_value v look] at eq
      exact (head_ne_all hv q b) eq
  | arr _ _ left right =>
    cases kind with
    | arr ka kb => intro q b eq; cases eq

/-! Distinct rigid atoms make the ordinary substitution injective. -/

theorem image_injective_eq (v : Fin n → Ty)
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    (head : ∀ i, HeadNeutral (v i))
    (oa : ObserverPairs.Ordinary a) (ka : HasKind (targetKinds n) a .star)
    (ob : ObserverPairs.Ordinary b) (kb : HasKind (targetKinds n) b .star)
    (eq : a.subst (substitute v) = b.subst (substitute v)) : a = b := by
  induction oa generalizing b with
  | var =>
    cases ob with
    | @var i =>
      cases ka with
      | var ha =>
        cases kb with
        | var hb =>
          have va := slot_value v ha
          have vb := slot_value v hb
          have atomEq : v ⟨_, bound_of_slot ha⟩ = v ⟨_, bound_of_slot hb⟩ := by
            simpa only [Ty.subst, va, vb] using eq
          have cv : Conv (v ⟨_, bound_of_slot ha⟩) (v ⟨_, bound_of_slot hb⟩) :=
            atomEq ▸ .refl
          have ij := distinct _ _ cv
          simpa using congrArg (fun z : Fin n => Ty.var z.val) ij
    | arr _ _ =>
      cases ka with
      | var look =>
        change (Ty.var _).subst (substitute v) = _ at eq
        rw [subst_var_value v look] at eq
        exact (head_ne_arr (head ⟨_, bound_of_slot look⟩) _ _ eq).elim
  | arr _ _ ia ib =>
    cases ob with
    | @var i =>
      cases ka with
      | arr ka₁ ka₂ =>
        change HasKind (targetKinds n) (.var i) .star at kb
        have look := kind_var_lookup kb
        simp only [Ty.subst] at eq
        change _ = substitute v i at eq
        rw [slot_value v look] at eq
        exact (head_ne_arr (head ⟨_, bound_of_slot look⟩) _ _ eq.symm).elim
    | arr ob₁ ob₂ =>
      cases ka with
      | arr ka₁ ka₂ =>
        cases kb with
        | arr kb₁ kb₂ =>
          simp only [Ty.subst] at eq
          obtain ⟨eq₁, eq₂⟩ := Ty.arr.inj eq
          congr 1
          · exact ia ka₁ ob₁ kb₁ eq₁
          · exact ib ka₂ ob₂ kb₂ eq₂

theorem image_injective_conv (v : Fin n → Ty)
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    (head : ∀ i, HeadNeutral (v i))
    (oa : ObserverPairs.Ordinary a) (ka : HasKind (targetKinds n) a .star)
    (ob : ObserverPairs.Ordinary b) (kb : HasKind (targetKinds n) b .star)
    (cv : Conv (a.subst (substitute v)) (b.subst (substitute v))) : a = b := by
  apply image_injective_eq v distinct head oa ka ob kb
  have na := image_normal v (fun i => by
    exact head_normal (head i)) oa ka
  have nb := image_normal v (fun i => by
    exact head_normal (head i)) ob kb
  exact (same_normal na nb cv)

/-! Conversion out of an ordinary image exposes the ordinary arrow shape. -/

theorem image_arrow (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i)) (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a) (kind : HasKind (targetKinds n) a .star)
    (cv : Conv (a.subst (substitute v)) (.arr x y)) :
    ∃ p q, a = .arr p q ∧ ObserverPairs.Ordinary p ∧ ObserverPairs.Ordinary q ∧
      HasKind (targetKinds n) p .star ∧ HasKind (targetKinds n) q .star ∧
      Conv (p.subst (substitute v)) x ∧ Conv (q.subst (substitute v)) y := by
  obtain ⟨z, left, right⟩ := convJoin cv
  have iz := image_normal v normal ordinary kind
  have eqz := normalStarEq iz left
  subst z
  obtain ⟨x', y', root, lx, ly⟩ := star_arrow right
  cases ordinary with
  | var =>
    cases kind with
    | var look =>
      change substitute v _ = _ at root
      rw [slot_value v look] at root
      exact (head_ne_arr (head ⟨_, bound_of_slot look⟩) _ _ root).elim
  | arr op oq =>
    cases kind with
    | arr kp kq =>
      obtain ⟨rfl, rfl⟩ := Ty.arr.inj root
      refine ⟨_, _, ?_, op, oq, kp, kq, ?_, ?_⟩
      · rfl
      · exact (starToConv lx).sym
      · exact (starToConv ly).sym

private theorem image_not_all_conv (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i)) (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a) (kind : HasKind (targetKinds n) a .star)
    (cv : Conv (a.subst (substitute v)) (.all q b)) : False := by
  obtain ⟨z, left, right⟩ := convJoin cv
  have iz := image_normal v normal ordinary kind
  have eqz := normalStarEq iz left
  subst z
  obtain ⟨_, root, _⟩ := star_all right
  exact (image_not_all v head ordinary kind _ _ root).elim

private theorem first_kind (ordinary : ObserverPairs.Ordinary t)
    (kind : HasKind d t .star) : F1.HasKind d t .star := by
  induction ordinary with
  | var => cases kind with | var look => exact .var look
  | arr _ _ left right =>
    cases kind with
    | arr ka kb => exact .arr (left ka) (right kb)

private theorem image_subst_ordinary (v w : Fin n → Ty)
    (atoms : ∀ i, (v i).subst s = w i)
    (ordinary : ObserverPairs.Ordinary a)
    (kind : HasKind (targetKinds n) a .star) :
    (a.subst (substitute v)).subst s = a.subst (substitute w) := by
  induction ordinary with
  | var =>
    cases kind with
    | var look =>
      change (substitute v _).subst s = substitute w _
      rw [slot_value v look, slot_value w look, atoms]
  | arr _ _ left right =>
    cases kind with
    | arr ka kb =>
      simp only [Ty.subst]
      congr 1
      · exact left ka
      · exact right kb

private theorem image_rename (v : Fin n → Ty)
    (ordinary : ObserverPairs.Ordinary a)
    (kind : HasKind (targetKinds n) a .star) :
    a.subst (substitute (fun i => (v i).rename Nat.succ)) =
      (a.subst (substitute v)).rename Nat.succ := by
  induction ordinary with
  | var =>
    cases kind with
    | var look =>
      change substitute (fun i => (v i).rename Nat.succ) _ =
        (substitute v _).rename Nat.succ
      rw [slot_value (fun i => (v i).rename Nat.succ) look, slot_value v look]
  | arr _ _ left right =>
    cases kind with
    | arr ka kb =>
      simp only [Ty.subst, Ty.rename]
      congr 1
      · exact left ka
      · exact right kb

private theorem conv_arr_parts {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x ∧ Conv b y := by
  obtain ⟨z, left, right⟩ := convJoin cv
  obtain ⟨a', b', rootLeft, la, lb⟩ := star_arrow left
  obtain ⟨x', y', rootRight, rx, ry⟩ := star_arrow right
  obtain ⟨rfl, rfl⟩ := Ty.arr.inj (rootLeft.symm.trans rootRight)
  exact ⟨(starToConv la).trans (starToConv rx).sym,
    (starToConv lb).trans (starToConv ry).sym⟩

private theorem covered_to_conv_arr (h : Covered s (.arr x y)) :
    Conv s (.arr x y) := by
  cases h with
  | same cv => exact cv
  | all _ cv => exact (NormalInversion.arrow_not_all cv.sym).elim

private theorem covered_to_conv_image (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i)) (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a)
    (kind : HasKind (targetKinds n) a .star)
    (h : Covered s (a.subst (substitute v))) :
    Conv s (a.subst (substitute v)) := by
  cases h with
  | same cv => exact cv
  | all _ cv => exact (image_not_all_conv v normal head ordinary kind cv.sym).elim

private theorem Covered.left_conv (h : Covered s t) (cv : Conv u s) :
    Covered u t := by
  induction h generalizing u with
  | same e => exact .same (cv.trans e)
  | all inner e ih =>
    apply Covered.all (ih (ConversionNormal.convRename cv Nat.succ)) e

/-! A neutral source term is read at an ordinary target type, while retaining
the actual source type at which its Fω derivation was found.  Its conversion
fields let a rigid atom stand for a target variable. -/
inductive ImageSpine (v : Fin n → Ty) (d : List Kind) (g Γ : List Ty) :
    Term → Ty → Ty → Prop where
  | var {i a s} :
      Γ[i]? = some a → g[i]? = some s →
      Conv (a.subst (substitute v)) s →
      HasType d g (.var i) s →
      ImageSpine v d g Γ (.var i) a s
  | app {f u a b sF sA sB} :
      ImageSpine v d g Γ f (.arr a b) sF →
      HasType d g u sA → Conv sF (.arr sA sB) →
      Conv (a.subst (substitute v)) sA →
      Conv (b.subst (substitute v)) sB →
      HasType d g (.app f u) sB →
      ImageSpine v d g Γ (.app f u) b sB
  | change {m a s t} :
      ImageSpine v d g Γ m a s → HasType d g m s → Conv s t →
      HasKind d t .star →
      ImageSpine v d g Γ m a t

theorem ImageSpine.ordinary (sp : ImageSpine v d g Γ m a s)
    (ok : OrdinaryCtx Γ) : ObserverPairs.Ordinary a := by
  induction sp with
  | var look _ _ _ => exact ok _ (List.mem_of_getElem? look)
  | app _ _ _ _ _ _ ih => cases ih with | arr _ right => exact right
  | change _ _ _ _ ih => exact ih

theorem ImageSpine.proper (sp : ImageSpine v d g Γ m a s)
    (ok : ProperCtx d' Γ) : HasKind d' a .star := by
  induction sp with
  | var look _ _ _ => exact ok _ (List.mem_of_getElem? look)
  | app _ _ _ _ _ _ ih => cases ih with | arr _ right => exact right
  | change _ _ _ _ ih => exact ih

private theorem ImageSpine.source_type (sp : ImageSpine v d g Γ m a s) :
    HasType d g m s := by
  induction sp with
  | var _ _ _ typed => exact typed
  | app _ _ _ _ _ typed _ => exact typed
  | change _ typed cv kind _ => exact .conv typed cv kind

private theorem ImageSpine.relation (sp : ImageSpine v d g Γ m a s) :
    Conv (a.subst (substitute v)) s := by
  induction sp with
  | var _ _ cv _ => exact cv
  | app _ _ _ _ cv _ => exact cv
  | change _ _ cv _ ih => exact ih.trans cv

private theorem ImageSpine.conv (sp : ImageSpine v d g Γ m a s)
    (typed : HasType d g m s) (cv : Conv s t)
    (kind : HasKind d t .star) : ImageSpine v d g Γ m a t := by
  exact .change sp typed cv kind

private theorem ImageSpine.sub (w : Fin n → Ty) (sp : ImageSpine v d g Γ m a s)
    (ordinary : OrdinaryCtx Γ) (proper : ProperCtx (targetKinds n) Γ)
    (env : LocalSubstitution.Valid d e q)
    (atoms : ∀ i, (v i).subst q = w i) :
    ImageSpine w e (g.map (Ty.subst q)) Γ m a (s.subst q) := by
  induction sp with
  | var lookA lookG cv typed =>
    have same := Eq.symm (image_subst_ordinary v w atoms
        (ordinary _ (List.mem_of_getElem? lookA))
        (proper _ (List.mem_of_getElem? lookA)))
    exact .var lookA (Finite.map_getElem? _ lookG)
      (same ▸ Rigid.raw_sub cv q)
      (PointwiseSource.substitute_types typed env)
  | app fn hu fnArr argCv resultCv typed ih =>
    have ofn := fn.ordinary ordinary
    have kfn := fn.proper proper
    cases ofn with
    | arr od oc =>
      cases kfn with
      | arr kd kc =>
        have domainSame := Eq.symm (image_subst_ordinary v w atoms od kd)
        have codomainSame := Eq.symm (image_subst_ordinary v w atoms oc kc)
        exact .app ih
          (PointwiseSource.substitute_types hu env) (Rigid.raw_sub fnArr q)
          (domainSame ▸ Rigid.raw_sub argCv q)
          (codomainSame ▸ Rigid.raw_sub resultCv q)
          (PointwiseSource.substitute_types typed env)
  | change _ typed cv kind ih =>
    exact .change ih (PointwiseSource.substitute_types typed env)
      (Rigid.raw_sub cv q) (LocalKinding.kind_subst kind env)

private theorem image_kind (v : Fin n → Ty)
    (atoms : ∀ i, HasKind d (v i) .star)
    (kind : HasKind (targetKinds n) a .star) :
    HasKind d (a.subst (substitute v)) .star := by
  apply LocalKinding.kind_subst kind
  intro i k look
  have hi : i < n := by
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp look
    simpa [targetKinds] using hi
  simp only [targetKinds, List.getElem?_replicate, if_pos hi,
    Option.some.injEq] at look
  subst k
  have look' : (List.replicate n Kind.star)[i]? = some Kind.star := by
    simp [hi]
  have hi' := bound_of_slot look'
  rw [slot_value v look']
  exact atoms ⟨i, hi'⟩

private theorem covered_inst_image (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i)) (head : ∀ i, HeadNeutral (v i))
    (ordinary : ObserverPairs.Ordinary a)
    (kind : HasKind (targetKinds n) a .star)
    (relation : Conv (a.subst (substitute v)) s)
    (covered : Covered s (.all k b)) (arg : Ty) :
    Covered s (instantiate b arg) := by
  cases covered with
  | same cv =>
    exact (image_not_all_conv v normal head ordinary kind (relation.trans cv)).elim
  | all inner cv =>
    obtain ⟨rfl, bodies⟩ := NormalInversion.all_parts cv
    have opened := inner.sub (FiniteClients.oneSub arg)
    rw [StateTransition.drop_rename] at opened
    exact opened.conv (LocalKinding.inst_congr bodies .refl)

private theorem ImageSpine.under_gen (v : Fin n → Ty)
    (sp : ImageSpine (fun i => (v i).rename Nat.succ) (k :: d)
      (g.map (Ty.rename Nat.succ)) Γ m a s)
    (reach : Covered s t) (ordinary : OrdinaryCtx Γ)
    (proper : ProperCtx (targetKinds n) Γ)
    (atoms : ∀ i, HasKind d (v i) .star) :
    ∃ s', ImageSpine v d g Γ m a s' ∧ Covered s' (.all k t) := by
  have oa := sp.ordinary ordinary
  have ka := sp.proper proper
  have rel := sp.relation
  have shiftedKind := image_kind (fun i => (v i).rename Nat.succ)
    (fun i => ProducersSyntax.omega_rename (e := k :: d) (r := Nat.succ)
      (atoms i) (by intro j l look; simpa using look)) ka
  have shifted := sp.conv sp.source_type rel.sym shiftedKind
  have out := ImageSpine.sub v shifted ordinary proper
    (LocalSubstitution.single_valid (SpliceOmega.filler_kind d k))
    (fun i => StateTransition.drop_rename (v i) (SpliceOmega.filler k))
  have drop := image_subst_ordinary
    (fun i => (v i).rename Nat.succ) v
    (fun i => StateTransition.drop_rename (v i) (SpliceOmega.filler k)) oa ka
  rw [SpliceOmega.reopen, drop] at out
  refine ⟨a.subst (substitute v), out, ?_⟩
  apply Covered.all
  · have inner := Covered.left_conv reach rel
    rw [image_rename v oa ka] at inner
    exact inner
  · exact .refl

abbrev ImageAlign (v : Fin n → Ty) (g Γ : List Ty) :=
  ∀ {i : Nat} {s : Ty}, g[i]? = some s →
    ∃ a, Γ[i]? = some a ∧ Conv (a.subst (substitute v)) s

private theorem map_align (v : Fin n → Ty) (Γ : List Ty) :
    ImageAlign v (Γ.map (Ty.subst (substitute v))) Γ := by
  intro i s look
  rw [List.getElem?_map] at look
  obtain ⟨a, here, rfl⟩ := Option.map_eq_some_iff.mp look
  exact ⟨a, here, .refl⟩

/-! The normal neutral reader. Implicit source generalization and
instantiation are removed while the target declaration remains fixed. -/
theorem expose_image (v : Fin n → Ty) (normal : ∀ i, BetaNormal (v i))
    (head : ∀ i, HeadNeutral (v i))
    (atoms : ∀ i, HasKind d (v i) .star)
    (h : HasType d g m t) (hn : Neutral m) {Γ : List Ty}
    (ordinary : OrdinaryCtx Γ) (proper : ProperCtx (targetKinds n) Γ)
    (align : ImageAlign v g Γ) :
    ∃ a s, ImageSpine v d g Γ m a s ∧ Covered s t := by
  induction h generalizing v Γ with
  | var look hk =>
    obtain ⟨a, here, cv⟩ := align look
    exact ⟨a, _, .var here look cv (.var look hk), .same .refl⟩
  | lam => cases hn
  | @app d g f a b u hf hu ihf ihu =>
    cases hn with
    | app nf =>
      obtain ⟨c, sF, fn, reach⟩ :=
        ihf v normal head atoms nf (Γ := Γ) ordinary proper align
      have oc := fn.ordinary ordinary
      have kc := fn.proper proper
      have sourceArrow := covered_to_conv_arr reach
      obtain ⟨p, q, rfl, op, oq, kp, kq, left, right⟩ :=
        image_arrow v (fun i => normal i) head oc kc
          (fn.relation.trans sourceArrow)
      exact ⟨q, b, .app fn hu sourceArrow left right (.app hf hu), .same .refl⟩
  | @gen k d g m b body ih =>
    obtain ⟨a, s, sp, reach⟩ := ih
      (fun i => (v i).rename Nat.succ)
      (fun i => ConversionNormal.normalRename (normal i) Nat.succ)
      (fun i => head_rename (head i) Nat.succ)
      (fun i => ProducersSyntax.omega_rename (atoms i)
        (e := k :: d) (r := Nat.succ)
        (by intro j l look; simpa using look)) hn
      (Γ := Γ) ordinary proper (by
        intro i s look
        rw [List.getElem?_map] at look
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp look
        obtain ⟨a, ha, cv⟩ := align hu
        have oa := ordinary _ (List.mem_of_getElem? ha)
        have ka := proper _ (List.mem_of_getElem? ha)
        refine ⟨a, ha, ?_⟩
        rw [image_rename v oa ka]
        exact ConversionNormal.convRename cv Nat.succ)
    obtain ⟨s', out, covered⟩ := ImageSpine.under_gen v sp reach ordinary proper atoms
    exact ⟨a, s', out, covered⟩
  | @inst d g m k b a body hk ih =>
    obtain ⟨c, s, sp, reach⟩ := ih v normal head atoms hn ordinary proper align
    have oc := sp.ordinary ordinary
    have kc := sp.proper proper
    exact ⟨c, s, sp,
      covered_inst_image v normal head oc kc sp.relation reach a⟩
  | @conv d g m a b body cv hk ih =>
    obtain ⟨c, s, sp, reach⟩ := ih v normal head atoms hn ordinary proper align
    exact ⟨c, s, sp, reach.conv cv⟩

private theorem ImageSpine.var_parts
    (sp : ImageSpine v d g Γ m a s) (shape : m = .var i) :
    ∃ a' s', Γ[i]? = some a' ∧ g[i]? = some s' ∧
      Conv (a'.subst (substitute v)) s' ∧
      Conv s' s ∧
      ImageSpine v d g Γ (.var i) a' s' := by
  induction sp with
  | var here there cv typed =>
    cases shape
    exact ⟨_, _, here, there, cv, .refl, .var here there cv typed⟩
  | app _ _ _ _ _ _ _ => cases shape
  | change inner _ cv _ ih =>
    obtain ⟨a', s', here, there, old, toInner, out⟩ := ih shape
    exact ⟨a', _, here, there, old, toInner.trans cv, out⟩

private theorem ImageSpine.app_parts
    (sp : ImageSpine v d g Γ m a s) (shape : m = .app f u) :
    ∃ x y sF sA, a = y ∧ ImageSpine v d g Γ f (.arr x y) sF ∧
      HasType d g u sA ∧ Conv sF (.arr sA s) ∧
      Conv (x.subst (substitute v)) sA ∧
      Conv (a.subst (substitute v)) s := by
  induction sp with
  | app fn hu fnArr argCv resultCv typed ih =>
    cases shape
    exact ⟨_, _, _, _, rfl, fn, hu, fnArr, argCv, resultCv⟩
  | var _ _ _ _ => cases shape
  | change inner typed cv kind ih =>
    obtain ⟨x, y, sF, sA, targetEq, fn, hu, fnArr, argCv, resultCv⟩ := ih shape
    exact ⟨x, y, sF, sA, targetEq, fn, hu,
      fnArr.trans (.arr .refl cv), argCv, resultCv.trans cv⟩

private theorem term_neutral (m : Term) (normal : redexes m = 0)
    (noLam : ∀ b, m ≠ .lam b) : Neutral m := by
  induction m with
  | var => exact .var
  | lam b => exact (noLam b rfl).elim
  | app f u ih _ =>
    simp only [redexes] at normal
    apply Neutral.app (ih (by omega) ?_)
    intro b eq
    cases eq
    change 1 + redexes (.lam b) + redexes u = 0 at normal
    omega

private theorem lower_aux (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i))
    (atoms : ∀ i, HasKind d (v i) .star)
    (head : ∀ i, HeadNeutral (v i))
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    {g Γ : List Ty} {m : Term} {e : Ty} (ordinary : OrdinaryCtx Γ)
    (proper : ProperCtx (targetKinds n) Γ)
    (align : ImageAlign v g Γ)
    (oe : ObserverPairs.Ordinary e) (ke : HasKind (targetKinds n) e .star)
    {t : Ty} (h : HasType d g m t)
    (cv : Conv (e.subst (substitute v)) t)
    (hn : redexes m = 0) : Simple (targetKinds n) Γ m e := by
  induction m generalizing d g Γ e t with
  | var i =>
    obtain ⟨a, s, sp, reach⟩ := expose_image v normal head atoms h .var ordinary proper align
    obtain ⟨a', s', here, _, atomCv, toCurrent, _⟩ := sp.var_parts rfl
    have covered := covered_to_conv_image v normal head oe ke (reach.conv cv.sym)
    have eq : a' = e := image_injective_conv v distinct head
      (ordinary _ (List.mem_of_getElem? here))
      (proper _ (List.mem_of_getElem? here)) oe ke
      (atomCv.trans (toCurrent.trans covered))
    cases eq
    exact .var here (ordinary _ (List.mem_of_getElem? here))
      (first_kind (ordinary _ (List.mem_of_getElem? here))
        (proper _ (List.mem_of_getElem? here)))
  | lam body ih =>
    have hExact := h.conv cv.sym (image_kind v atoms ke)
    obtain (shape | shape) := NormalInversion.lambda_normal_shape hExact
      (image_normal v normal oe ke)
    · obtain ⟨x, y, eq⟩ := shape
      have shapeConv : Conv (e.subst (substitute v)) (.arr x y) := by
        rw [eq]
        exact .refl
      obtain ⟨p, q, eqE, op, oq, kp, kq, _, _⟩ :=
        image_arrow v normal head oe ke shapeConv
      cases eqE
      obtain ⟨x', y', hbody, dom, cod⟩ := NormalInversion.arrow_lambda hExact
      have bodyType := hbody.conv cod (image_kind v atoms kq)
      have bodyAlign : ImageAlign v (x' :: g) (p :: Γ) := by
        intro i s look
        cases i with
        | zero => cases look; exact ⟨p, rfl, dom.sym⟩
        | succ i =>
          obtain ⟨a, here, cv⟩ := align look
          exact ⟨a, here, cv⟩
      have bodyOrdinary : OrdinaryCtx (p :: Γ) := by
        intro a mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact op
        · exact ordinary _ mem
      have bodyProper : ProperCtx (targetKinds n) (p :: Γ) := by
        intro a mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact kp
        · exact proper _ mem
      have bodyLow : Simple (targetKinds n) (p :: Γ) body q := by
        apply ih atoms bodyOrdinary bodyProper bodyAlign oq kq
        · exact bodyType
        · exact .refl
        · simpa [redexes] using hn
      exact .lam op (first_kind op kp) bodyLow
    · obtain ⟨k, b, eq⟩ := shape
      exact (image_not_all v head oe ke k b eq).elim
  | app f u ihf ihu =>
    have parts := hn
    simp only [redexes] at parts
    have hnf : redexes f = 0 := by omega
    have hnu : redexes u = 0 := by omega
    obtain ⟨a, s, sp, reach⟩ := expose_image v normal head atoms h
      (term_neutral _ hn (by intro b eq; cases eq)) ordinary proper align
    obtain ⟨x, y, sF, sA, targetEq, fn, arg, fnArr, argCv, resultCv⟩ :=
      sp.app_parts rfl
    have covered := covered_to_conv_image v normal head oe ke (reach.conv cv.sym)
    have eq : a = e := image_injective_conv v distinct head
      (sp.ordinary ordinary) (sp.proper proper) oe ke
      (resultCv.trans covered)
    cases eq
    cases targetEq
    have fnOrd := fn.ordinary ordinary
    have fnKind := fn.proper proper
    cases fnOrd with
    | arr ox oy =>
      cases fnKind with
      | arr kx ky =>
        have lowFn := ihf atoms ordinary proper align (.arr ox oy) (.arr kx ky)
          fn.source_type fn.relation hnf
        have lowArg : Simple (targetKinds n) Γ u x := by
          apply ihu atoms ordinary proper align ox kx
          · exact arg
          · exact argCv
          · exact hnu
        exact .app lowFn lowArg

/-! Public interface. The source context and result are the same ordinary
arrow trees after replacing their variables by rigid atoms. -/
theorem lower (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i))
    (atoms : ∀ i, HasKind d (v i) .star)
    (head : ∀ i, HeadNeutral (v i))
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    {Γ : List Ty} {m : Term} {e : Ty}
    (ordinary : OrdinaryCtx Γ)
    (proper : ProperCtx (targetKinds n) Γ)
    (oe : ObserverPairs.Ordinary e)
    (ke : HasKind (targetKinds n) e .star)
    (h : HasType d (Γ.map (Ty.subst (substitute v))) m
      (e.subst (substitute v)))
    (hn : redexes m = 0) : Simple (targetKinds n) Γ m e := by
  exact lower_aux v normal atoms head distinct ordinary proper
    (map_align v Γ) oe ke h .refl hn

theorem lower_typing (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i))
    (atoms : ∀ i, HasKind d (v i) .star)
    (head : ∀ i, HeadNeutral (v i))
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    {Γ : List Ty} {m : Term} {e : Ty}
    (ordinary : OrdinaryCtx Γ)
    (proper : ProperCtx (targetKinds n) Γ)
    (oe : ObserverPairs.Ordinary e)
    (ke : HasKind (targetKinds n) e .star)
    (h : HasType d (Γ.map (Ty.subst (substitute v))) m
      (e.subst (substitute v)))
    (hn : redexes m = 0) : F1.HasType (targetKinds n) Γ m e :=
  (lower v normal atoms head distinct ordinary proper oe ke h hn).first

theorem lower_empty (v : Fin n → Ty)
    (normal : ∀ i, BetaNormal (v i))
    (atoms : ∀ i, HasKind d (v i) .star)
    (head : ∀ i, HeadNeutral (v i))
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    {m : Term} {e : Ty}
    (oe : ObserverPairs.Ordinary e)
    (ke : HasKind (targetKinds n) e .star)
    (h : HasType d [] m (e.subst (substitute v)))
    (hn : redexes m = 0) :
    F1.HasType [] [] m (SchemeObservation.independent n e) := by
  have exact : F1.HasType (targetKinds n) [] m e :=
    lower_typing v normal atoms head distinct (by simp [OrdinaryCtx])
      (by simp [ProperCtx]) oe ke h hn
  exact Producers.generalize_many n (d := []) (g := []) (by simpa using exact)

end FrontierResearch.Lowering.RigidAtoms
