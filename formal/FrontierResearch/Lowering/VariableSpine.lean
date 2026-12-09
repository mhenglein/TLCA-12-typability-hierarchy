import FrontierResearch.Lowering.SelectedBranch
import FrontierResearch.Lowering.NormalProducer

/-! Exact retyping of a normal head applied to a list of atomic variables. -/
namespace FrontierResearch.Lowering.VariableSpine

open Problem5 Problem5.Omega Splice SingleRedex NormalProducer ObserverVariable

/-- A variable spine may use either entry of y:B, x:A and may repeat it. -/
def arguments (js : List (Fin 2)) : List Term := js.map (fun j => .var j.val)

private def dropAt (i : Nat) : Nat → Nat
  | 0 => i
  | j+1 => j

private theorem subst_vars (m : Term) (r : Nat → Nat) :
    Subject.subst (fun i => .var (r i)) m = Subject.rename r m := by
  induction m generalizing r with
  | var => rfl
  | app f t hf ht => simp [Subject.subst, Subject.rename, hf, ht]
  | lam b ih =>
    simp only [Subject.subst, Subject.rename, Term.lam.injEq]
    rw [← ih]
    congr 1
    funext i
    cases i <;> rfl

private theorem inst_var (b : Term) (i : Nat) :
    Subject.inst b (.var i) = Subject.rename (dropAt i) b := by
  rw [Subject.inst, ← subst_vars]
  congr 1
  funext j
  cases j <;> rfl

private theorem redexes_rename (m : Term) (r : Nat → Nat) :
    redexes (Subject.rename r m) = redexes m := by
  induction m generalizing r with
  | var => rfl
  | lam b ih => exact ih _
  | app f v hf hv =>
    simp only [Subject.rename, redexes]
    rw [hf, hv]
    cases f <;> rfl

private theorem unrename (m : Term) {r : Nat → Nat} {g ctx : List Ty}
    (same : ∀ i, ctx[i]? = g[r i]?) (ht : Simple d g (Subject.rename r m) t) :
    Simple d ctx m t := by
  induction m generalizing r g ctx t with
  | var i =>
    cases ht with
    | var look ho hk => exact .var ((same i).trans look) ho hk
  | app f v hf hv =>
    cases ht with
    | app fn arg => exact .app (hf same fn) (hv same arg)
  | lam b ih =>
    cases ht with
    | lam ord kind body =>
      apply Simple.lam ord kind (ih (r := upRen r) _ body)
      intro i
      cases i with
      | zero => rfl
      | succ i => exact same i

private theorem expand (look : G[i]? = some a) (oa : ObserverPairs.Ordinary a)
    (ka : F1.HasKind D a .star) (ht : Simple D G (Subject.inst b (.var i)) t) :
    Simple D G (.app (.lam b) (.var i)) t := by
  rw [inst_var] at ht
  have same : ∀ j, (a :: G)[j]? = G[dropAt i j]? := by
    rintro (_ | j)
    · exact look.symm
    · rfl
  exact .app (.lam oa ka (unrename b same ht)) (.var look oa ka)

private theorem replace_head (vs : List Term)
    (replace : ∀ {a}, Simple d g f a → Simple d g f' a)
    (ht : Simple d g (apps f vs) t) : Simple d g (apps f' vs) t := by
  induction vs generalizing f f' t with
  | nil => exact replace ht
  | cons v vs ih =>
    apply ih (f := .app f v) (f' := .app f' v) _ ht
    intro a step
    cases step with
    | app fn arg => exact .app (replace fn) arg

private theorem steps_apps (h : Subject.Steps f g) (vs : List Term) :
    Subject.Steps (apps f vs) (apps g vs) := by
  induction vs generalizing f g with
  | nil => exact h
  | cons v vs ih => exact ih (h.under_app (.refl _))

private theorem arg_decl (j : Fin 2) : ∃ a, G[j.val]? = some a ∧
    ObserverPairs.Ordinary a ∧ F1.HasKind D a .star := by
  obtain ⟨i,bound⟩ := j
  match i with
  | 0 => exact ⟨Y,rfl,.var,.var rfl⟩
  | 1 => exact ⟨X,rfl,.var,.var rfl⟩
  | _+2 => omega

/-- A normal head followed by any number of x or y arguments has a simply
typed derivation at its exact atom whenever Fω types the application there. -/
theorem simple (js : List (Fin 2))
    (hn : redexes s = 0) (h : HasType D G (apps s (arguments js)) X) :
    Simple D G (apps s (arguments js)) X := by
  induction js generalizing s with
  | nil =>
    change HasType D G s X at h
    obtain rfl := SelectedBranch.normal_is_x h hn
    exact .var (i := 1) rfl .var (.var rfl)
  | cons j js ih =>
    have rest : ∀ z ∈ arguments (j :: js), redexes z = 0 := by
      intro z mem
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
      rfl
    obtain ⟨⟨b,rfl⟩,_⟩ := SelectedBranch.one_redex (v := .var j.val) h hn rest
    have head : Subject.Steps (.app (.lam b) (.var j.val)) (Subject.inst b (.var j.val)) :=
      .cons (.beta _ _) (.refl _)
    have wf : ∀ a ∈ G, HasKind D a .star := by
      intro a mem
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact .var rfl
    have reduced := SpliceOmega.typing_steps h wf (steps_apps head (arguments js))
    have norm : redexes (Subject.inst b (.var j.val)) = 0 := by rw [inst_var,redexes_rename]; exact hn
    have prev := ih norm reduced
    obtain ⟨a,look,oa,ka⟩ := arg_decl j
    exact replace_head (arguments js) (fun ht => expand look oa ka ht) prev

/-- Repeated variables can merge when substituting under a second lambda.
Both selectors retain the given result regardless of the erased argument. -/
theorem controls : Simple D G (apps Term.kestrel (arguments [1,1])) X ∧
    Simple D G (apps (.lam (.lam (.var 0))) (arguments [0,1])) X := by
  constructor
  · exact .app (.app (.lam .var (.var rfl) (.lam .var (.var rfl)
      (.var (i := 1) rfl .var (.var rfl)))) (.var (i := 1) rfl .var (.var rfl)))
      (.var (i := 1) rfl .var (.var rfl))
  · exact .app (.app (.lam .var (.var rfl) (.lam .var (.var rfl)
      (.var (i := 0) rfl .var (.var rfl)))) (.var (i := 0) rfl .var (.var rfl)))
      (.var (i := 1) rfl .var (.var rfl))

/-- Exact lowering for the original saturated operator. All trailing
arguments may be variables in any order, and t may be any normal term. -/
theorem operator (js : List (Fin 2)) (sc : Scoped s t (arguments js))
    (ns : redexes s = 0) (nt : redexes t = 0)
    (src : HasType [] [] (Splice.operator s t (arguments js)) (.arr W W)) :
    F1.HasType [] [] (Splice.operator s t (arguments js)) (.arr W W) := by
  have hs := ((SpliceOmega.omega_iff sc).mp src).1
  exact (SelectedBranch.lower_iff sc nt src).mpr (simple js ns hs).first

/-- One closed, compound operand gives (λz.(z z) x) I in the same context. -/
def compoundExample : Term :=
  .app (.lam (.app (.app (.var 0) (.var 0)) (.var 2))) Term.identity

private theorem simple_lookup (h : Simple d g (.var i) a) : g[i]? = some a := by
  cases h with | var look _ _ => exact look

private theorem self_app_not_simple : ¬ Simple d g (.app (.var i) (.var i)) a := by
  intro h
  cases h with
  | app fn arg =>
    have bad := Option.some.inj ((simple_lookup arg).symm.trans (simple_lookup fn))
    have sz := congrArg sizeOf bad
    simp at sz
    omega

/-- The variable assumption matters for the three-rule conclusion. This
non-erasing redex has the required F₁ result with a polymorphic parameter. -/
theorem compound_control :
    NonErasingControl.nonErasing compoundExample = true ∧ redexes compoundExample = 1 ∧
    F1.HasType D G compoundExample X ∧ ¬ Simple D G compoundExample X := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · let u := Rigid.unitTy
    have ku : F1.HasKind D u .star := .all (.arr (.var rfl) (.var rfl))
    have z : F1.HasType D (u :: G) (.var 0) u := .var rfl ku
    have atU : F1.HasType D (u :: G) (.var 0) (.arr u u) := F1.HasType.inst z ku
    have zz : F1.HasType D (u :: G) (.app (.var 0) (.var 0)) u := .app atU z
    have atX : F1.HasType D (u :: G) (.app (.var 0) (.var 0)) (.arr X X) :=
      F1.HasType.inst zz (show F1.HasKind D X .star from .var rfl)
    have x : F1.HasType D (u :: G) (.var 2) X := .var rfl (.var rfl)
    have id : F1.HasType D G Term.identity u :=
      .gen (.lam (.var rfl) (.var rfl (.var rfl)))
    exact .app (.lam ku (.app atX x)) id
  · intro h
    cases h with
    | app fn _ =>
      cases fn with
      | lam _ _ body =>
        cases body with
        | app zz _ => exact self_app_not_simple zz

end FrontierResearch.Lowering.VariableSpine
