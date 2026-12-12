import FrontierResearch.Lowering.ProbeLiveFamily

/-! A bare input X pins the argument of a shared first-order binder.
Here only X itself is marked. An arrow or a universal erases every
mark below its root. -/
namespace FrontierResearch.Lowering.ProbeLiveHead
open Problem5 Problem5.Omega OmegaConstructorModel OmegaConstructorSound
open ConversionNormal ProbeSelfInput ArrowPrefixes

private def zero : (k : Kind) → Sem Prop k
  | .star => False
  | .arr _ j => fun _ => zero j

private def model : Model Prop := ⟨fun _ _ => False,fun _ _ => False,zero⟩

private def Off : (k : Kind) → Sem Prop k → Prop
  | .star => fun p => ¬ p
  | .arr i j => fun f => ∀ x, Off i x → Off j (f x)

private theorem off (k : Kind) : Off k (zero k) := by
  induction k with
  | star => exact id
  | arr _ _ _ ih => exact fun _ _ => ih

private theorem quiet (h : HasKind d t k) (ρ : KEnv Prop d)
    (env : ∀ {i j} (pos : d[i]? = some j), Off j (lookup ρ pos)) :
    Off k (interp_of_kind model ρ h) := by
  induction h with
  | var pos => rw [interp_var ρ pos]; exact env pos
  | arr a b => rw [interp_arr ρ a b]; exact id
  | all a => rw [interp_all ρ a]; exact id
  | abs a ih =>
    rw [interp_abs ρ a]
    intro x hx
    apply ih (.cons x ρ)
    intro i j pos
    cases i with
    | zero => cases pos; exact hx
    | succ i => rw [lookup_succ (ρ := ρ) (i := i) pos x]; exact env pos
  | app f a l r =>
    rw [interp_app ρ f a]
    exact l ρ env _ (r ρ env)

private def Marked (ρ : KEnv Prop d) (i : Nat) :=
  ∀ {j k} (pos : d[j]? = some k), lookup ρ pos = zero k ∨ (j = i ∧ k = .star)

private theorem zeros (pos : d[j]? = some k) :
    lookup (defaultEnv model d) pos = zero k := by
  induction d generalizing j with
  | nil => simp at pos
  | cons a d ih =>
    cases j with
    | zero => cases pos; rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at pos
      rw [defaultEnv,lookup_succ (i := j) pos]
      exact ih pos

private theorem mark (hit : d[i]? = some Kind.star) :
    ∃ ρ : KEnv Prop d, Marked ρ i ∧ lookup ρ hit = (True : Prop) := by
  induction d generalizing i with
  | nil => simp at hit
  | cons a d ih =>
    cases i with
    | zero =>
      cases hit
      refine ⟨.cons True (defaultEnv model d),?_,rfl⟩
      intro j k pos
      cases j with
      | zero => cases pos; exact .inr ⟨rfl,rfl⟩
      | succ j =>
        left
        simp only [List.getElem?_cons_succ] at pos
        rw [lookup_succ (ρ := defaultEnv model d) (p := .star) (i := j) pos True]
        exact zeros pos
    | succ i =>
      simp only [List.getElem?_cons_succ] at hit
      obtain ⟨ρ,ok,eq⟩ := ih hit
      refine ⟨.cons (zero a) ρ,?_,?_⟩
      · intro j k pos
        cases j with
        | zero => cases pos; exact .inl rfl
        | succ j =>
          simp only [List.getElem?_cons_succ] at pos
          rw [lookup_succ (i := j) pos]
          exact (ok pos).imp_right (fun r => ⟨congrArg Nat.succ r.1,r.2⟩)
      · rw [lookup_succ (i := i) hit,eq]

/-- In a normal application the operator is neutral. A neutral head
other than X returns zero even if an argument contains X. -/
private theorem neutral (h : HasKind d t k) (n : BetaNormal t)
    (ok : Marked ρ i) (ne : ∀ q b, t ≠ .abs q b) :
    interp_of_kind model ρ h = zero k ∨ (t = .var i ∧ k = .star) := by
  induction h with
  | var pos =>
    rw [interp_var ρ pos]
    exact (ok pos).imp_right (fun r => ⟨congrArg Ty.var r.1,r.2⟩)
  | arr a b => rw [interp_arr ρ a b]; exact Or.inl rfl
  | all a => rw [interp_all ρ a]; exact Or.inl rfl
  | abs => exact (ne _ _ rfl).elim
  | app f a ih _ =>
    cases n with
    | app nf _ na =>
      rcases ih nf ok na with eq | ⟨_,bad⟩
      · rw [interp_app ρ f a,eq]; exact Or.inl rfl
      · cases bad

private theorem only (hk : F1.FirstKind k) (h : HasKind d t k)
    (n : BetaNormal t) (ok : Marked ρ i) (on : ¬ Off k (interp_of_kind model ρ h)) :
    t = liveConstant k (.var i) := by
  induction k generalizing d t i with
  | star =>
    have ne : ∀ q b, t ≠ .abs q b := by rintro q b rfl; cases h
    rcases neutral h n ok ne with eq | ⟨eq,_⟩
    · rw [eq] at on; exact (on (off _)).elim
    · exact eq
  | arr a j _ ih =>
    cases a with
    | arr => cases hk.ok
    | star =>
      have fj : F1.FirstKind j := ⟨by simpa [F1.firstKind] using hk.ok⟩
      by_cases lam : ∃ q b, t = .abs q b
      · obtain ⟨q,b,rfl⟩ := lam
        cases h with
        | abs body =>
          cases n with
          | abs nb =>
            rw [interp_abs ρ body] at on
            change ¬ ∀ x, (¬ x) → Off j (interp_of_kind model (.cons (q := .star) x ρ) body) at on
            obtain ⟨x,bad⟩ := Classical.not_forall.mp on
            have no : ¬ x := fun yes => bad (fun nx => (nx yes).elim)
            have eq : x = False := propext (iff_false_intro no)
            subst x
            have next : Marked (.cons (q := .star) False ρ) (i+1) := by
              intro l k pos
              cases l with
              | zero => cases pos; exact .inl rfl
              | succ l =>
                rw [lookup_succ (ρ := ρ) (p := .star) (i := l) pos False]
                exact (ok pos).imp_right (fun r => ⟨congrArg Nat.succ r.1,r.2⟩)
            exact congrArg (Ty.abs .star) (ih fj body nb next (fun h => bad (fun _ => h)))
      · rcases neutral h n ok (fun q b eq => lam ⟨q,b,eq⟩) with eq | ⟨_,bad⟩
        · rw [eq] at on; exact (on (off _)).elim
        · cases bad

open FiniteClients (prefixSub oneSub)
open OpenObservations (quantify)

/-- Any instantiation of the one-binder context whose expression
becomes the proper variable i has a unique argument up to conversion.
Other positions of the caller context may have higher kinds. -/
theorem pin (hk : F1.FirstKind k) (ha : HasKind [k] a .star)
    (hf : HasKind d f k) (hit : d[i]? = some .star)
    (eq : Conv (a.subst (prefixSub [f])) (.var i)) :
    Conv f (liveConstant k (.var i)) := by
  obtain ⟨ρ,marked,yes⟩ := mark hit
  let x := interp_of_kind model ρ hf
  have ks : SubKinds [k] d (prefixSub [f]) := by
    intro j q pos
    cases j with
    | zero => cases pos; exact hf
    | succ => simp at pos
  have ag : Agrees model ks (.cons x .nil) ρ := by
    intro j q pos
    cases j with
    | zero => cases pos; rfl
    | succ => simp at pos
  have hot : ¬ Off k x := by
    intro cool
    have no := quiet ha (.cons x .nil) (by
      intro j q pos
      cases j with
      | zero => cases pos; exact cool
      | succ => simp at pos)
    have root := interp_conv (M := model) (LocalKinding.kind_subst ha ks) (.var hit) eq ρ
    rw [interp_subst ha ks _ _ ag,interp_var ρ hit,yes] at root
    rw [root] at no
    exact no trivial
  let nf := ConversionKeys.key hf
  have kn := LocalKinding.key_kind hf
  have on : ¬ Off k (interp_of_kind model ρ kn) := by
    rw [← interp_conv hf kn nf.property.2 ρ]
    exact hot
  rw [← only hk kn nf.property.1 marked on]
  exact nf.property.2

/-- Read the result without referring to the particular lookup proof.
The context d lists all outer binders in innermost-first order. -/
theorem response (hk : F1.FirstKind k) (kp : HasKind [] p .star)
    (ha : HasKind [k] a .star) (eq : Conv p (quantify [k] (.arr a b)))
    (hit : d[i]? = some .star)
    (kt : F1.HasKind [] (quantify d (.arr (.var i) x)) .star)
    (use : HasType [] [p] (.var 0) (quantify d (.arr (.var i) x))) :
    Conv (b.subst (prefixSub [liveConstant k (.var i)])) x := by
  obtain ⟨e,xs,u,v,_,args,_,_,one,two,res⟩ := ArrowRequests.extract kp eq use kt
  obtain ⟨rfl,left,right⟩ := parts res
  cases args with
  | @cons f _ _ _ hf rest =>
    cases rest
    have c := pin hk ha hf hit (one.trans left)
    apply Conv.trans _ (two.trans right)
    apply ConversionReflection.subst_congr
    intro j
    cases j with
    | zero => exact c.sym
    | succ => exact .refl

theorem unique (hk : F1.FirstKind k) (kp : HasKind [] p .star)
    (hp : Has [k] p) (hit : d[i]? = some .star)
    (kt : F1.HasKind [] (quantify d (.arr (.var i) x)) .star)
    (ku : F1.HasKind [] (quantify d (.arr (.var i) y)) .star)
    (l : HasType [] [p] (.var 0) (quantify d (.arr (.var i) x)))
    (r : HasType [] [p] (.var 0) (quantify d (.arr (.var i) y))) : Conv x y := by
  obtain ⟨a,b,kp',eq⟩ := ProbeWidth.expose kp hp
  cases kp' with
  | all inner =>
    cases inner with
    | arr ha _ =>
      exact (response hk kp ha eq hit kt l).sym.trans (response hk kp ha eq hit ku r)

end FrontierResearch.Lowering.ProbeLiveHead
