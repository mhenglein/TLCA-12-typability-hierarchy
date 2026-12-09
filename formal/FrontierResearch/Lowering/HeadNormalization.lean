import FrontierResearch.Lowering.Inhabitation

/-! Closed F₁ typings terminate on a weak-head machine. A proper type is
interpreted by the stacks against which a closure must terminate. The empty
stack belongs to each interpretation. No reduction is performed under a lambda. -/
namespace FrontierResearch.Lowering.HeadNormalization

open Problem5 Problem5.Omega

/-- A suspended term together with the environment of its free indices. -/
inductive Closure where
  | neutral
  | close (term : Term) (env : List Closure)

/-- A finite machine evaluation to a lambda with no pending argument or to a neutral head. -/
inductive Stops : Closure → List Closure → Prop where
  | neutral : Stops .neutral stack
  | done : Stops (.close (.lam b) env) []
  | lookup : env[i]? = some c → Stops c stack → Stops (.close (.var i) env) stack
  | enter : Stops (.close b (a :: env)) stack → Stops (.close (.lam b) env) (a :: stack)
  | push : Stops (.close f env) (.close u env :: stack) → Stops (.close (.app f u) env) stack

private structure Test where
  admits : List Closure → Prop
  nil : admits []

private def Real (c : Closure) (t : Test) := ∀ stack, t.admits stack → Stops c stack

private def emptyStack : Test := ⟨fun s => s = [], rfl⟩

private def arrow (a b : Test) : Test :=
  ⟨fun | [] => True | v :: s => Real v a ∧ b.admits s, trivial⟩

private def allTests {α : Type} (base : α) (family : α → Test) : Test :=
  ⟨fun s => ∃ x, (family x).admits s, ⟨base, (family base).nil⟩⟩

private def Sem : Kind → Type
  | .star => Test
  | .arr k j => Sem k → Sem j

private inductive KEnv : List Kind → Type where
  | nil : KEnv []
  | cons {k : Kind} {d : List Kind} : Sem k → KEnv d → KEnv (k :: d)

private def lookup : (ρ : KEnv d) → {i : Nat} → {k : Kind} → d[i]? = some k → Sem k
  | .cons x _, 0, _, h => by cases h; exact x
  | .cons _ ρ, i + 1, k, h => lookup ρ (i := i) (k := k) h
  | .nil, _, _, h => by simp at h

private def defaultSem : (k : Kind) → Sem k
  | .star => emptyStack
  | .arr _ j => fun _ => defaultSem j

private def interp (ρ : KEnv d) (k : Kind) : Ty → Sem k
  | .var i => if h : d[i]? = some k then lookup ρ h else defaultSem k
  | .arr a b => match k with
    | .star => arrow (interp ρ .star a) (interp ρ .star b)
    | .arr dom cod => defaultSem (.arr dom cod)
  | .all q b => match k with
    | .star => allTests (defaultSem q) (fun x => interp (.cons x ρ) .star b)
    | .arr dom cod => defaultSem (.arr dom cod)
  | .abs _ b => match k with
    | .arr .star j => fun x => interp (.cons x ρ) j b
    | .arr (.arr dom cod) j => defaultSem (.arr (.arr dom cod) j)
    | .star => defaultSem .star
  | .app f a => interp ρ (.arr .star k) f (interp ρ .star a)

/- The following substitution laws are the kind-environment argument of
   Inhabitation, here interpreted in stack tests. The order-one restriction
   is used in the abstraction and application cases. -/
private theorem interp_rename
    (h : F1.HasKind d t k) (r : Nat → Nat) (ρ : KEnv d) (σ : KEnv e)
    (hr : ∀ {i q}, d[i]? = some q → e[r i]? = some q)
    (hs : ∀ {i q} (hd : d[i]? = some q),
      lookup σ (hr hd) = lookup ρ hd) :
    interp σ k (t.rename r) = interp ρ k t := by
  induction t generalizing d e k r ρ σ with
  | var i =>
      cases h with
      | @var d i k hv _ =>
          have hv' := hr hv
          simp only [Ty.rename, interp, hv, hv']
          simpa using hs hv
  | arr a b ia ib =>
      cases h with
      | @arr d a b ha hb =>
          simp only [Ty.rename, interp]
          rw [ia ha r ρ σ hr hs, ib hb r ρ σ hr hs]
  | all q b ih =>
      cases h with
      | @all q d b _ hb =>
          simp only [Ty.rename, interp]
          apply congrArg (allTests (defaultSem q))
          funext x
          exact ih hb (upRen r) (.cons x ρ) (.cons x σ) (by
            intro i j hi
            cases i with
            | zero => exact hi
            | succ i => exact hr hi) (by
            intro i j hi
            cases i with
            | zero => rfl
            | succ i => exact hs hi)
  | abs q b ih =>
      cases h with
      | @abs j d b _ hb =>
          simp only [Ty.rename, interp]
          funext x
          exact ih hb (upRen r) (.cons x ρ) (.cons x σ) (by
            intro i l hi
            cases i with
            | zero => simpa [upRen] using hi
            | succ i => simpa [upRen] using hr hi) (by
            intro i l hi
            cases i with
            | zero => rfl
            | succ i => exact hs hi)
  | app f a ihf iha =>
      cases h with
      | @app j d f a _ hf ha =>
          simp only [Ty.rename, interp]
          rw [ihf hf r ρ σ hr hs, iha ha r ρ σ hr hs]

private theorem lookup_succ {ρ : KEnv d} {i : Nat} {k q : Kind}
    (h : d[i]? = some k) (x : Sem q) :
    lookup (.cons x ρ) (i := i + 1) (k := k) (by simpa using h) = lookup ρ h := by
  cases i <;> rfl

private theorem lift_subst_val
    {d e : List Kind} {s : Nat → Ty} (ρ : KEnv d) (σ : KEnv e)
    (hsk : ∀ {i q}, d[i]? = some q → F1.HasKind e (s i) q)
    (hval : ∀ {i q} (hd : d[i]? = some q),
      interp σ q (s i) = lookup ρ hd) (x : Sem p) :
    ∀ {i q} (hi : (p :: d)[i]? = some q),
      interp (.cons x σ) q (liftSub s i) = lookup (.cons x ρ) hi := by
  intro i q hi
  cases i with
  | zero =>
      cases hi
      simp [liftSub, interp, lookup]
  | succ i =>
      have hdi : d[i]? = some q := by simpa using hi
      have heq := interp_rename (d := e) (t := s i) (k := q)
        (e := p :: e) (hsk hdi) Nat.succ (ρ := σ)
        (σ := .cons x σ)
        (fun {_ _} h => by simpa using h)
        (fun {_ _} h => by
          simpa using (lookup_succ h x))
      calc
        interp (.cons x σ) q (liftSub s (i + 1)) =
            interp (.cons x σ) q ((s i).rename Nat.succ) := by rfl
        _ = lookup ρ hdi := heq.trans (hval hdi)
        _ = lookup (.cons x ρ) hi := by
          symm
          simpa using (lookup_succ (ρ := ρ) hdi x)

private theorem interp_subst
    (h : F1.HasKind d t k) (s : Nat → Ty) (e : List Kind)
    (ρ : KEnv d) (σ : KEnv e)
    (hsk : ∀ {i q}, d[i]? = some q → F1.HasKind e (s i) q)
    (hval : ∀ {i q} (hd : d[i]? = some q),
      interp σ q (s i) = lookup ρ hd) :
    interp σ k (t.subst s) = interp ρ k t := by
  induction t generalizing d e k s ρ σ with
  | var i =>
      cases h with
      | @var d i k hv _ =>
          simp only [Ty.subst, interp, hv]
          simpa using hval hv
  | arr a b ia ib =>
      cases h with
      | @arr d a b ha hb =>
          simp only [Ty.subst, interp]
          rw [ia ha s e ρ σ hsk hval, ib hb s e ρ σ hsk hval]
  | all q b ih =>
      cases h with
      | @all q d b _ hb =>
          simp only [Ty.subst, interp]
          apply congrArg (allTests (defaultSem q))
          funext x
          exact ih hb (liftSub s) (q :: e) (.cons x ρ) (.cons x σ)
            (Inhabitation.lift_subst_kind (p := q) hsk)
            (lift_subst_val (p := q) (ρ := ρ) (σ := σ) hsk hval x)
  | abs q b ih =>
      cases h with
      | @abs j d b _ hb =>
          simp only [Ty.subst, interp]
          funext x
          exact ih hb (liftSub s) (.star :: e) (.cons x ρ) (.cons x σ)
            (Inhabitation.lift_subst_kind (p := .star) hsk)
            (lift_subst_val (p := .star) (ρ := ρ) (σ := σ) hsk hval x)
  | app f a ihf iha =>
      cases h with
      | @app j d f a _ hf ha =>
          simp only [Ty.subst, interp]
          rw [ihf hf s e ρ σ hsk hval, iha ha s e ρ σ hsk hval]

private theorem interp_instantiate [F1.FirstKind q]
    (hd : F1.FirstContext d) (h : F1.HasKind (q :: d) b k)
    (ha : F1.HasKind d a q) (ρ : KEnv d) :
    interp ρ k (instantiate b a) =
      interp (.cons (interp ρ q a) ρ) k b := by
  let s : Nat → Ty := fun
    | 0 => a
    | n + 1 => .var n
  have hsub := interp_subst h s d (.cons (interp ρ q a) ρ) ρ
    (by
      intro i q' hi
      cases i with
      | zero => cases hi; exact ha
      | succ i =>
          have hdi : d[i]? = some q' := by simpa using hi
          letI := Inhabitation.first_context_kind hd hdi
          exact .var hdi)
    (by
      intro i q' hi
      cases i with
      | zero =>
          cases hi
          simp [s, lookup]
      | succ i =>
          have hdi : d[i]? = some q' := by simpa using hi
          change interp ρ q' (.var i) =
            lookup (.cons (interp ρ q a) ρ) hi
          rw [show interp ρ q' (.var i) = lookup ρ hdi by
            simp [interp, hdi]]
          symm
          simpa using (lookup_succ (ρ := ρ) hdi (interp ρ q a)))
  change interp ρ k (Ty.subst s b) =
    interp (.cons (interp ρ q a) ρ) k b
  exact hsub

private theorem interp_conv (hd : F1.FirstContext d) (h : F1.Conv d k a b)
    (ρ : KEnv d) : interp ρ k a = interp ρ k b := by
  induction h with
  | refl hk => rfl
  | sym h ih => exact (ih hd ρ).symm
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hd ρ).trans (ih₂ hd ρ)
  | beta hb ha hr =>
      simpa [interp] using (interp_instantiate hd hb ha ρ).symm
  | arr h₁ h₂ ih₁ ih₂ =>
      simp only [interp]
      rw [ih₁ hd ρ, ih₂ hd ρ]
  | all h ih =>
      simp only [interp]
      apply congrArg (allTests _)
      funext x
      exact ih ⟨inferInstance, hd⟩ (.cons x ρ)
  | abs h ih =>
      simp only [interp]
      funext x
      exact ih ⟨inferInstance, hd⟩ (.cons x ρ)
  | app h₁ h₂ ih₁ ih₂ =>
      simp only [interp]
      rw [ih₁ hd ρ, ih₂ hd ρ]


private def Values (ρ : KEnv d) (g : List Ty) (vs : List Closure) :=
  ∀ {i : Nat} {a : Ty}, g[i]? = some a →
    ∃ c, vs[i]? = some c ∧ Real c (interp ρ .star a)

private theorem values_shift {ρ : KEnv d} (vals : Values ρ g vs) (wf : ∀ a ∈ g, F1.HasKind d a .star)
    (x : Sem q) : Values (.cons x ρ) (g.map (Ty.rename Nat.succ)) vs := by
  intro i t look
  rw [List.getElem?_map] at look
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨c, hc, real⟩ := vals ha
  refine ⟨c, hc, ?_⟩
  have mem : a ∈ g := List.mem_of_getElem? ha
  rw [interp_rename (wf _ mem) Nat.succ ρ (.cons x ρ)
    (fun {_ _} h => h) (fun {_ _} h => lookup_succ h x)]
  exact real

private theorem realizes (h : F1.HasType d g m a) (hd : F1.FirstContext d)
    (wf : ∀ t ∈ g, F1.HasKind d t .star) (ρ : KEnv d) (vals : Values ρ g vs) :
    Real (.close m vs) (interp ρ .star a) := by
  induction h generalizing vs with
  | var look _ =>
    obtain ⟨c, hc, real⟩ := vals look
    exact fun s hs => .lookup hc (real s hs)
  | lam ha _ ih =>
    intro s hs
    cases s with
    | nil => exact .done
    | cons arg s =>
      obtain ⟨argReal, allowed⟩ := hs
      apply Stops.enter
      apply ih hd _ ρ _ s allowed
      · intro t ht
        obtain rfl | mem := List.mem_cons.mp ht
        · exact ha
        · exact wf t mem
      · intro i t look
        cases i with
        | zero => cases look; exact ⟨arg, rfl, argReal⟩
        | succ i => exact vals look
  | app _ _ f u =>
    exact fun s hs => .push (f hd wf ρ vals _ ⟨u hd wf ρ vals, hs⟩)
  | gen _ ih =>
    intro s hs
    obtain ⟨x, hx⟩ := hs
    apply ih ⟨inferInstance, hd⟩ _ (.cons x ρ) (values_shift vals wf x) s hx
    intro t mem
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
    exact Inhabitation.kind_rename_succ (wf u hu)
  | @inst _ _ _ q b u hm hu ih =>
    obtain hb := F1.Boundary.typing_is_proper hm
    cases hb with
    | all hk =>
      rw [interp_instantiate hd hk hu ρ]
      exact fun s hs => ih hd wf ρ vals s ⟨interp ρ q u, hs⟩
  | conv _ eq _ ih =>
    rw [← interp_conv hd eq ρ]
    exact ih hd wf ρ vals

private def defaultEnv : (d : List Kind) → KEnv d
  | [] => .nil
  | q :: d => .cons (defaultSem q) (defaultEnv d)

/-- Closed term contexts give evaluation from the empty environment. -/
theorem closed_stops (h : F1.HasType d [] m a) (hd : F1.FirstContext d) :
    Stops (.close m []) [] := by
  let t := interp (defaultEnv d) .star a
  exact realizes h hd (by simp) (defaultEnv d) (by intro i a look; simp at look) [] t.nil

/-- Open assumptions may instead be interpreted by neutral closures, which
stop with any pending stack. On a closed looping term they are never reached. -/
theorem typable_stops (h : F1.Typable m) : ∃ vs, Stops (.close m vs) [] := by
  obtain ⟨d, g, a, hd, wf, ty⟩ := h
  let vs := List.replicate g.length Closure.neutral
  have vals : Values (defaultEnv d) g vs := by
    intro i t look
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp look
    exact ⟨.neutral, by simp [vs, hi], fun _ _ => .neutral⟩
  exact ⟨vs, realizes ty hd wf (defaultEnv d) vals [] (interp _ .star a).nil⟩

private inductive Delta : Closure → Prop where
  | value (env) : Delta (.close Term.selfApp env)
  | ref : env[i]? = some c → Delta c → Delta (.close (.var i) env)

private inductive Loop : Closure → List Closure → Prop where
  | call : Delta callee → Delta arg → Loop callee (arg :: stack)
  | body : Delta arg → Loop (.close (.app (.var 0) (.var 0)) (arg :: env)) stack

private theorem excludes_loop (st : Stops c s) : ¬ Loop c s := by
  induction st with
  | neutral =>
    intro loop
    cases loop with
    | call fn _ => cases fn
  | done => intro loop; cases loop
  | lookup look _ ih =>
    intro loop
    cases loop with
    | call fn arg =>
      cases fn with
      | ref look' actual =>
        obtain rfl := Option.some.inj (look.symm.trans look')
        exact ih (.call actual arg)
  | enter _ ih =>
    intro loop
    cases loop with
    | call fn arg =>
      cases fn with
      | value => exact ih (.body arg)
  | push _ ih =>
    intro loop
    cases loop with
    | call fn _ => cases fn
    | body arg => exact ih (.call (.ref rfl arg) (.ref rfl arg))

/-- The unreduced self-application loop runs forever under any environment
and stack. Variable thunks can grow, and all still point to the same lambda. -/
theorem loop_never_stops (env stack : List Closure) :
    ¬ Stops (.close (.app Term.selfApp Term.selfApp) env) stack := by
  intro st
  cases st with
  | push sub => exact excludes_loop sub (.call (.value _) (.value _))

theorem loop_not_typable : ¬ F1.Typable (.app Term.selfApp Term.selfApp) := by
  intro typed
  obtain ⟨vs, st⟩ := typable_stops typed
  exact loop_never_stops vs [] st

end FrontierResearch.Lowering.HeadNormalization
