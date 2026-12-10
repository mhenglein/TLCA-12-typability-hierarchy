import FrontierResearch.Lowering.ScopeProbe

/-! The raw structural factorisation behind Q095.

The two probe bodies are compared after the same scoped substitutions.  The
walker follows a child on which the first pair differs.  At a changing
variable it calls `ScopeProbe.extract`, which closes all binders already
crossed with a closed term of the right kind.  Thus the returned factor always
lives in the original context, even when the changing occurrence is below
type abstractions or universals. -/
namespace FrontierResearch.Lowering.ProbeFactor

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients (oneSub)
open ScopeProbe

private theorem sample_cons (k : Kind) (ks : List Kind) (t : Ty) :
    ScopeProbe.sample (k :: ks) t = liftSub (ScopeProbe.sample ks t) := by
  rfl

/-! If the left body is a changing variable, the opposite body supplies the
reverse factor. -/
private theorem left_variable
    {ctx : List Kind} {ks : List Kind} {kq : Kind} {i : Nat} {q a b c e : Ty}
    (hq : HasKind (ks ++ .star :: ctx) q kq)
    (ha : HasKind ctx a .star) (_hb : HasKind ctx b .star)
    (hc : HasKind ctx c .star) (_he : HasKind ctx e .star)
    (first : (Ty.var i).subst (ScopeProbe.sample ks a) =
      q.subst (ScopeProbe.sample ks c))
    (second : (Ty.var i).subst (ScopeProbe.sample ks b) =
      q.subst (ScopeProbe.sample ks e))
    (distinct : (Ty.var i).subst (ScopeProbe.sample ks a) ≠
      (Ty.var i).subst (ScopeProbe.sample ks b)) :
    ∃ body, HasKind (.star :: ctx) body .star ∧
      (instantiate body a = c ∧ instantiate body b = e ∨
        instantiate body c = a ∧ instantiate body e = b) := by
  by_cases varying : ScopeProbe.sample ks a i ≠ ScopeProbe.sample ks b i
  · have first' : ScopeProbe.sample ks a i = q.subst (ScopeProbe.sample ks c) := by
      simpa only [Ty.subst] using first
    have second' : ScopeProbe.sample ks b i = q.subst (ScopeProbe.sample ks e) := by
      simpa only [Ty.subst] using second
    obtain ⟨body, bodyKind, left, right⟩ :=
      ScopeProbe.extract ks hq ha hc first' second' varying
    exact ⟨body, bodyKind, .inr ⟨left, right⟩⟩
  · have same : ScopeProbe.sample ks a i = ScopeProbe.sample ks b i :=
      Classical.byContradiction (fun h => varying h)
    exact False.elim (distinct (by simpa only [Ty.subst] using same))

/-! If the right body is a changing variable, the left body supplies the
forward factor. -/
private theorem right_variable
    {ctx : List Kind} {ks : List Kind} {kp : Kind} {i : Nat} {p a b c e : Ty}
    (hp : HasKind (ks ++ .star :: ctx) p kp)
    (ha : HasKind ctx a .star) (_hb : HasKind ctx b .star)
    (hc : HasKind ctx c .star) (_he : HasKind ctx e .star)
    (first : p.subst (ScopeProbe.sample ks a) =
      (Ty.var i).subst (ScopeProbe.sample ks c))
    (second : p.subst (ScopeProbe.sample ks b) =
      (Ty.var i).subst (ScopeProbe.sample ks e))
    (distinct : p.subst (ScopeProbe.sample ks a) ≠
      p.subst (ScopeProbe.sample ks b)) :
    ∃ body, HasKind (.star :: ctx) body .star ∧
      (instantiate body a = c ∧ instantiate body b = e ∨
        instantiate body c = a ∧ instantiate body e = b) := by
  by_cases varying : ScopeProbe.sample ks c i ≠ ScopeProbe.sample ks e i
  · have first' : ScopeProbe.sample ks c i = p.subst (ScopeProbe.sample ks a) := by
      simpa only [Ty.subst] using first.symm
    have second' : ScopeProbe.sample ks e i = p.subst (ScopeProbe.sample ks b) := by
      simpa only [Ty.subst] using second.symm
    obtain ⟨body, bodyKind, left, right⟩ :=
      ScopeProbe.extract ks hp hc ha first' second' varying
    exact ⟨body, bodyKind, .inl ⟨left, right⟩⟩
  · have same : ScopeProbe.sample ks c i = ScopeProbe.sample ks e i :=
      Classical.byContradiction (fun h => varying h)
    apply False.elim
    apply distinct
    exact first.trans (by simpa only [Ty.subst] using same) |>.trans second.symm

/-! Full raw walker.  The two bodies may have different kinds: equality of
their instantiated subterms is enough, and `ScopeProbe.extract` handles the
only place where a proper input can vary. -/
theorem raw_factor_full
    {ctx ks : List Kind} {kp kq : Kind} {p q a b c e : Ty}
    (hp : HasKind (ks ++ .star :: ctx) p kp)
    (hq : HasKind (ks ++ .star :: ctx) q kq)
    (ha : HasKind ctx a .star) (hb : HasKind ctx b .star)
    (hc : HasKind ctx c .star) (he : HasKind ctx e .star)
    (first : p.subst (ScopeProbe.sample ks a) =
      q.subst (ScopeProbe.sample ks c))
    (second : p.subst (ScopeProbe.sample ks b) =
      q.subst (ScopeProbe.sample ks e))
    (distinct : p.subst (ScopeProbe.sample ks a) ≠
      p.subst (ScopeProbe.sample ks b)) :
    ∃ body, HasKind (.star :: ctx) body .star ∧
      (instantiate body a = c ∧ instantiate body b = e ∨
        instantiate body c = a ∧ instantiate body e = b) := by
  induction p generalizing ks kp kq q a b c e with
  | var i =>
      exact left_variable hq ha hb hc he first second distinct
  | arr p₁ p₂ ih₁ ih₂ =>
      cases hp with
      | arr hp₁ hp₂ =>
          cases q with
          | var i =>
              exact right_variable (.arr hp₁ hp₂) ha hb hc he first second distinct
          | arr q₁ q₂ =>
              cases hq with
              | arr hq₁ hq₂ =>
                  have first' :
                      Ty.arr (p₁.subst (ScopeProbe.sample ks a))
                        (p₂.subst (ScopeProbe.sample ks a)) =
                        Ty.arr (q₁.subst (ScopeProbe.sample ks c))
                          (q₂.subst (ScopeProbe.sample ks c)) := by
                    simpa only [Ty.subst] using first
                  have second' :
                      Ty.arr (p₁.subst (ScopeProbe.sample ks b))
                        (p₂.subst (ScopeProbe.sample ks b)) =
                        Ty.arr (q₁.subst (ScopeProbe.sample ks e))
                          (q₂.subst (ScopeProbe.sample ks e)) := by
                    simpa only [Ty.subst] using second
                  have leftFirst := (Ty.arr.inj first').1
                  have leftSecond := (Ty.arr.inj second').1
                  have rightFirst := (Ty.arr.inj first').2
                  have rightSecond := (Ty.arr.inj second').2
                  by_cases leftDiff :
                      p₁.subst (ScopeProbe.sample ks a) ≠
                        p₁.subst (ScopeProbe.sample ks b)
                  · exact ih₁ hp₁ hq₁ ha hb hc he leftFirst leftSecond leftDiff
                  · have leftSame :
                        p₁.subst (ScopeProbe.sample ks a) =
                          p₁.subst (ScopeProbe.sample ks b) :=
                      Classical.byContradiction (fun h => leftDiff h)
                    have rightDiff :
                        p₂.subst (ScopeProbe.sample ks a) ≠
                          p₂.subst (ScopeProbe.sample ks b) := by
                      intro rightSame
                      apply distinct
                      change Ty.arr (p₁.subst (ScopeProbe.sample ks a))
                          (p₂.subst (ScopeProbe.sample ks a)) =
                        Ty.arr (p₁.subst (ScopeProbe.sample ks b))
                          (p₂.subst (ScopeProbe.sample ks b))
                      rw [leftSame, rightSame]
                    exact ih₂ hp₂ hq₂ ha hb hc he rightFirst rightSecond rightDiff
          | all l qbody =>
              exact False.elim (by
                have bad : Ty.arr (p₁.subst (ScopeProbe.sample ks a))
                    (p₂.subst (ScopeProbe.sample ks a)) =
                    .all l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | abs l qbody =>
              exact False.elim (by
                have bad : Ty.arr (p₁.subst (ScopeProbe.sample ks a))
                    (p₂.subst (ScopeProbe.sample ks a)) =
                    .abs l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | app qf qa =>
              exact False.elim (by
                have bad : Ty.arr (p₁.subst (ScopeProbe.sample ks a))
                    (p₂.subst (ScopeProbe.sample ks a)) =
                    .app (qf.subst (ScopeProbe.sample ks c))
                      (qa.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
  | all k pbody ih =>
      cases hp with
      | all hpbody =>
          cases q with
          | var i =>
              exact right_variable (.all hpbody) ha hb hc he first second distinct
          | arr q₁ q₂ =>
              exact False.elim (by
                have bad : Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .arr (q₁.subst (ScopeProbe.sample ks c))
                      (q₂.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | all l qbody =>
              cases hq with
              | all hqbody =>
                  have first' :
                      Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                        Ty.all l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                    simpa only [Ty.subst] using first
                  obtain ⟨kindEq, firstBody⟩ := Ty.all.inj first'
                  cases kindEq
                  have second' :
                      Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks b))) =
                        Ty.all k (qbody.subst (liftSub (ScopeProbe.sample ks e))) := by
                    simpa only [Ty.subst] using second
                  have secondBody := (Ty.all.inj second').2
                  have bodyDiff :
                      pbody.subst (liftSub (ScopeProbe.sample ks a)) ≠
                        pbody.subst (liftSub (ScopeProbe.sample ks b)) := by
                    intro same
                    apply distinct
                    change Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                      Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks b)))
                    rw [same]
                  rw [← sample_cons] at firstBody secondBody bodyDiff
                  exact ih (ks := k :: ks) hpbody hqbody ha hb hc he
                    firstBody secondBody bodyDiff
          | abs l qbody =>
              exact False.elim (by
                have bad : Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .abs l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | app qf qa =>
              exact False.elim (by
                have bad : Ty.all k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .app (qf.subst (ScopeProbe.sample ks c))
                      (qa.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
  | abs k pbody ih =>
      cases hp with
      | abs hpbody =>
          cases q with
          | var i =>
              exact right_variable (.abs hpbody) ha hb hc he first second distinct
          | arr q₁ q₂ =>
              exact False.elim (by
                have bad : Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .arr (q₁.subst (ScopeProbe.sample ks c))
                      (q₂.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | all l qbody =>
              exact False.elim (by
                have bad : Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .all l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | abs l qbody =>
              cases hq with
              | abs hqbody =>
                  have first' :
                      Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                        Ty.abs l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                    simpa only [Ty.subst] using first
                  obtain ⟨kindEq, firstBody⟩ := Ty.abs.inj first'
                  cases kindEq
                  have second' :
                      Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks b))) =
                        Ty.abs k (qbody.subst (liftSub (ScopeProbe.sample ks e))) := by
                    simpa only [Ty.subst] using second
                  have secondBody := (Ty.abs.inj second').2
                  have bodyDiff :
                      pbody.subst (liftSub (ScopeProbe.sample ks a)) ≠
                        pbody.subst (liftSub (ScopeProbe.sample ks b)) := by
                    intro same
                    apply distinct
                    change Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                      Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks b)))
                    rw [same]
                  rw [← sample_cons] at firstBody secondBody bodyDiff
                  exact ih (ks := k :: ks) hpbody hqbody ha hb hc he
                    firstBody secondBody bodyDiff
          | app qf qa =>
              exact False.elim (by
                have bad : Ty.abs k (pbody.subst (liftSub (ScopeProbe.sample ks a))) =
                    .app (qf.subst (ScopeProbe.sample ks c))
                      (qa.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
  | app pf pa ihf iha =>
      cases hp with
      | app hpf hpa =>
          cases q with
          | var i =>
              exact right_variable (.app hpf hpa) ha hb hc he first second distinct
          | arr q₁ q₂ =>
              exact False.elim (by
                have bad : Ty.app (pf.subst (ScopeProbe.sample ks a))
                    (pa.subst (ScopeProbe.sample ks a)) =
                    .arr (q₁.subst (ScopeProbe.sample ks c))
                      (q₂.subst (ScopeProbe.sample ks c)) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | all l qbody =>
              exact False.elim (by
                have bad : Ty.app (pf.subst (ScopeProbe.sample ks a))
                    (pa.subst (ScopeProbe.sample ks a)) =
                    .all l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | abs l qbody =>
              exact False.elim (by
                have bad : Ty.app (pf.subst (ScopeProbe.sample ks a))
                    (pa.subst (ScopeProbe.sample ks a)) =
                    .abs l (qbody.subst (liftSub (ScopeProbe.sample ks c))) := by
                  simpa only [Ty.subst] using first
                cases bad)
          | app qf qa =>
              cases hq with
              | app hqf hqa =>
                  have first' :
                      Ty.app (pf.subst (ScopeProbe.sample ks a))
                        (pa.subst (ScopeProbe.sample ks a)) =
                        Ty.app (qf.subst (ScopeProbe.sample ks c))
                          (qa.subst (ScopeProbe.sample ks c)) := by
                    simpa only [Ty.subst] using first
                  have second' :
                      Ty.app (pf.subst (ScopeProbe.sample ks b))
                        (pa.subst (ScopeProbe.sample ks b)) =
                        Ty.app (qf.subst (ScopeProbe.sample ks e))
                          (qa.subst (ScopeProbe.sample ks e)) := by
                    simpa only [Ty.subst] using second
                  have leftFirst := (Ty.app.inj first').1
                  have leftSecond := (Ty.app.inj second').1
                  have rightFirst := (Ty.app.inj first').2
                  have rightSecond := (Ty.app.inj second').2
                  by_cases leftDiff :
                      pf.subst (ScopeProbe.sample ks a) ≠
                        pf.subst (ScopeProbe.sample ks b)
                  · exact ihf hpf hqf ha hb hc he leftFirst leftSecond leftDiff
                  · have leftSame :
                        pf.subst (ScopeProbe.sample ks a) =
                          pf.subst (ScopeProbe.sample ks b) :=
                      Classical.byContradiction (fun h => leftDiff h)
                    have rightDiff :
                        pa.subst (ScopeProbe.sample ks a) ≠
                          pa.subst (ScopeProbe.sample ks b) := by
                      intro rightSame
                      apply distinct
                      change Ty.app (pf.subst (ScopeProbe.sample ks a))
                          (pa.subst (ScopeProbe.sample ks a)) =
                        Ty.app (pf.subst (ScopeProbe.sample ks b))
                          (pa.subst (ScopeProbe.sample ks b))
                      rw [leftSame, rightSame]
                    exact iha hpa hqa ha hb hc he rightFirst rightSecond rightDiff

/-! Public weak Q095 interface over the full raw Fω tree. -/
theorem weak_factor
    {d : List Kind} {kq : Kind} {p q a b c e : Ty}
    (hp : HasKind (.star :: d) p .star)
    (hq : HasKind (.star :: d) q kq)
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
    raw_factor_full (ctx := d) (ks := []) hp hq ha hb hc he first second distinct
  have forward (u v : Ty) (hu : instantiate body u = v) :
      Conv (.app (.abs .star body) u) v :=
    Conv.beta.trans (hu ▸ Conv.refl)
  rcases alternatives with ⟨left, right⟩ | ⟨left, right⟩
  · exact .inl ⟨.abs .star body, .abs bodyKind, forward a c left,
      forward b e right⟩
  · exact .inr ⟨.abs .star body, .abs bodyKind, forward c a left,
      forward e b right⟩

end FrontierResearch.Lowering.ProbeFactor
