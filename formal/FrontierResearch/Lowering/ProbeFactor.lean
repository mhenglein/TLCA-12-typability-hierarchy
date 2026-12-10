import FrontierResearch.Lowering.UnaryRigidity

namespace FrontierResearch.Lowering.ProbeFactor

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients (oneSub)

inductive BinderFree : Ty → Prop where
  | var : BinderFree (.var i)
  | arr : BinderFree a → BinderFree b → BinderFree (.arr a b)
  | app : BinderFree f → BinderFree a → BinderFree (.app f a)

private theorem binderFree_noAbs (h : BinderFree t) : ∀ k b, t ≠ .abs k b := by
  induction h with
  | var => intro k b eq; cases eq
  | arr _ _ _ _ => intro k b eq; cases eq
  | app _ _ _ _ => intro k b eq; cases eq

theorem binderFree_normal (h : BinderFree t) : BetaNormal t := by
  induction h with
  | var => exact .var
  | arr _ _ l r => exact .arr l r
  | app hF _ hFn hAn => exact .app hFn hAn (binderFree_noAbs hF)

theorem kind_unique (h : HasKind d t k) : ∀ {j}, HasKind d t j → k = j := by
  induction h with
  | var look =>
      intro j h'
      cases h' with
      | var look' => exact Option.some.inj (look.symm.trans look')
  | arr ha hb iha ihb =>
      intro j h'
      cases h' with
      | arr ha' hb' =>
          have left := iha ha'
          have right := ihb hb'
          cases left
          cases right
          rfl
  | all hb ih =>
      intro j h'
      cases h' with
      | all hb' => exact congrArg (fun x => Kind.star) (ih hb')
  | abs hb ih =>
      intro j h'
      cases h' with
      | abs hb' =>
          have eq := ih hb'
          cases eq
          rfl
  | app hf ha ihf iha =>
      intro j h'
      cases h' with
      | app hf' ha' =>
          have eq := ihf hf'
          exact (Kind.arr.inj eq).2

theorem raw_factor
    {d : List Kind} {k : Kind} {p q a b c e : Ty}
    (hp : HasKind (.star :: d) p k)
    (hq : HasKind (.star :: d) q k)
    (np : BinderFree p) (nq : BinderFree q)
    (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hc : HasKind d c .star) (he : HasKind d e .star)
    (first : instantiate p a = instantiate q c)
    (second : instantiate p b = instantiate q e)
    (distinct : instantiate p a ≠ instantiate p b) :
    ∃ k, HasKind (.star :: d) k .star ∧
      ((instantiate k a = c ∧ instantiate k b = e) ∨
        (instantiate k c = a ∧ instantiate k e = b)) := by
  induction np generalizing k q a b c e with
  | var =>
      rename_i i
      cases i with
      | zero =>
          cases hp
          rename_i look
          have hk : k = Kind.star := by simpa using (Option.some.inj look).symm
          subst k
          have hq' : HasKind (.star :: d) q .star := by
            simpa using hq
          refine ⟨q, hq', .inr ?_⟩
          constructor
          · simpa [instantiate, Ty.subst] using first.symm
          · simpa [instantiate, Ty.subst] using second.symm
      | succ i =>
          exact False.elim (distinct (by simp [instantiate, Ty.subst]))
  | arr np na ihp iha =>
      rename_i l r
      cases hp with
      | arr hl hr =>
      cases q with
      | var j =>
          cases j with
          | zero =>
              refine ⟨.arr l r, .arr hl hr, .inl ?_⟩
              constructor
              · simpa [instantiate, Ty.subst] using first
              · simpa [instantiate, Ty.subst] using second
          | succ j =>
              exact False.elim (by
                have bad : Ty.arr (instantiate l a) (instantiate r a) = .var j := by
                  simpa [instantiate, Ty.subst] using first
                cases bad)
      | arr x y =>
          cases hq with
          | arr hxl hyr =>
                  cases nq with
                  | arr nx ny =>
                      have first' :
                          Ty.arr (instantiate l a) (instantiate r a) =
                            Ty.arr (instantiate x c) (instantiate y c) := by
                        simpa [instantiate, Ty.subst] using first
                      have second' :
                          Ty.arr (instantiate l b) (instantiate r b) =
                            Ty.arr (instantiate x e) (instantiate y e) := by
                        simpa [instantiate, Ty.subst] using second
                      have leftFirst := (Ty.arr.inj first').1
                      have leftSecond := (Ty.arr.inj second').1
                      have rightFirst := (Ty.arr.inj first').2
                      have rightSecond := (Ty.arr.inj second').2
                      by_cases leftDiff : instantiate l a ≠ instantiate l b
                      · exact ihp hl hxl nx ha hb hc he leftFirst leftSecond leftDiff
                      · have leftSame : instantiate l a = instantiate l b := by
                          exact Classical.byContradiction (fun h => leftDiff h)
                        have rightDiff : instantiate r a ≠ instantiate r b := by
                          intro rightSame
                          apply distinct
                          change Ty.arr (instantiate l a) (instantiate r a) =
                            Ty.arr (instantiate l b) (instantiate r b)
                          rw [leftSame, rightSame]
                        exact iha hr hyr ny ha hb hc he rightFirst rightSecond rightDiff
      | all k t =>
          exact False.elim (by
            have bad : Ty.arr (instantiate l a) (instantiate r a) =
                .all k (instantiate t c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
      | abs k t =>
          exact False.elim (by
            have bad : Ty.arr (instantiate l a) (instantiate r a) =
                .abs k (instantiate t c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
      | app f x =>
          exact False.elim (by
            have bad : Ty.arr (instantiate l a) (instantiate r a) =
                .app (instantiate f c) (instantiate x c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
  | app np na ihp iha =>
      rename_i f x
      cases hp with
      | app hf hx =>
          cases q with
      | var j =>
          cases j with
          | zero =>
              cases hq
              rename_i look
              have hk : k = Kind.star := by simpa using (Option.some.inj look).symm
              subst k
              refine ⟨.app f x, .app hf hx, .inl ?_⟩
              constructor
              · simpa [instantiate, Ty.subst] using first
              · simpa [instantiate, Ty.subst] using second
          | succ j =>
              exact False.elim (by
                have bad : Ty.app (instantiate f a) (instantiate x a) = .var j := by
                  simpa [instantiate, Ty.subst] using first
                cases bad)
      | arr l r =>
          exact False.elim (by
            have bad : Ty.app (instantiate f a) (instantiate x a) =
                .arr (instantiate l c) (instantiate r c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
      | all k t =>
          exact False.elim (by
            have bad : Ty.app (instantiate f a) (instantiate x a) =
                .all k (instantiate t c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
      | abs k t =>
          exact False.elim (by
            have bad : Ty.app (instantiate f a) (instantiate x a) =
                .abs k (instantiate t c) := by
              simpa [instantiate, Ty.subst] using first
            cases bad)
      | app g y =>
          cases hq with
          | app hg hy =>
                  cases nq with
                  | app ng ny =>
                      have first' :
                          Ty.app (instantiate f a) (instantiate x a) =
                            Ty.app (instantiate g c) (instantiate y c) := by
                        simpa [instantiate, Ty.subst] using first
                      have second' :
                          Ty.app (instantiate f b) (instantiate x b) =
                            Ty.app (instantiate g e) (instantiate y e) := by
                        simpa [instantiate, Ty.subst] using second
                      have leftFirst := (Ty.app.inj first').1
                      have leftSecond := (Ty.app.inj second').1
                      have rightFirst := (Ty.app.inj first').2
                      have rightSecond := (Ty.app.inj second').2
                      have fKind := LocalKinding.kind_inst hf ha
                      have gKind := LocalKinding.kind_inst hg hc
                      rw [← leftFirst] at gKind
                      have kindEq := kind_unique fKind gKind
                      cases (Kind.arr.inj kindEq).1
                      by_cases leftDiff : instantiate f a ≠ instantiate f b
                      · exact ihp hf hg ng ha hb hc he leftFirst leftSecond leftDiff
                      · have leftSame : instantiate f a = instantiate f b := by
                          exact Classical.byContradiction (fun h => leftDiff h)
                        have rightDiff : instantiate x a ≠ instantiate x b := by
                          intro rightSame
                          apply distinct
                          change Ty.app (instantiate f a) (instantiate x a) =
                            Ty.app (instantiate f b) (instantiate x b)
                          rw [leftSame, rightSame]
                        exact iha hx hy ny ha hb hc he rightFirst rightSecond rightDiff

/-! Public weak Q095 interface.  `p` and `q` are the two normalized fresh
probe bodies; the conclusion is already phrased as a unary constructor in the
original context. -/
theorem weak_factor
    {d : List Kind} {k : Kind} {p q a b c e : Ty}
    (hp : HasKind (.star :: d) p k)
    (hq : HasKind (.star :: d) q k)
    (np : BinderFree p) (nq : BinderFree q)
    (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hc : HasKind d c .star) (he : HasKind d e .star)
    (first : instantiate p a = instantiate q c)
    (second : instantiate p b = instantiate q e)
    (distinct : instantiate p a ≠ instantiate p b) :
    (∃ K, HasKind d K (Kind.arr .star .star) ∧
      Conv (.app K a) c ∧ Conv (.app K b) e) ∨
    (∃ K, HasKind d K (Kind.arr .star .star) ∧
      Conv (.app K c) a ∧ Conv (.app K e) b) := by
  obtain ⟨body, bodyKind, alternatives⟩ :=
    raw_factor hp hq np nq ha hb hc he first second distinct
  have forward (u v : Ty) (hu : instantiate body u = v) :
      Conv (.app (.abs .star body) u) v :=
    Conv.beta.trans (hu ▸ Conv.refl)
  rcases alternatives with ⟨left, right⟩ | ⟨left, right⟩
  · exact .inl ⟨.abs .star body, .abs bodyKind, forward a c left,
      forward b e right⟩
  · exact .inr ⟨.abs .star body, .abs bodyKind, forward c a left,
      forward e b right⟩

end FrontierResearch.Lowering.ProbeFactor
