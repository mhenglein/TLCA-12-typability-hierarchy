import FrontierResearch.Lowering.OmegaConstructorSound
import FrontierResearch.Lowering.ProbeWidth

/-! Detect dependence on a fresh type variable, even under binders.
A marked first-order constructor whose value depends on that variable
on a clean input must remain marked for *all* inputs. -/
namespace FrontierResearch.Lowering.ProbeLiveSupport

open Problem5 Problem5.Omega OmegaConstructorModel OmegaConstructorSound ConversionNormal

/-- A neutral head accumulates the marks of its arguments. To test
a function, give it an unmarked neutral argument and test the result. -/
private def probes : (k : Kind) → (Prop → Sem Prop k) × (Sem Prop k → Prop)
  | .star => (id,id)
  | .arr i j =>
    (fun p f => (probes j).1 (p ∨ (probes i).2 f),
     fun g => (probes j).2 (g ((probes i).1 False)))

private abbrev head (k : Kind) := (probes k).1
private abbrev seen (k : Kind) := (probes k).2

private def model : Model Prop := ⟨Or,fun k f => f (head k False),fun k => head k False⟩

private def Clean : (k : Kind) → Sem Prop k → Prop
  | .star => fun p => ¬ p
  | .arr i j => fun f => ∀ x, Clean i x → Clean j (f x)

private def Full : (k : Kind) → Sem Prop k → Prop
  | .star => fun p => p
  | .arr _ j => fun f => ∀ x, Full j (f x)

private def LEv : (k : Kind) → Sem Prop k → Sem Prop k → Prop
  | .star => fun p q => p → q
  | .arr i j => fun f g => ∀ x y, LEv i x y → LEv j (f x) (g y)

private theorem pure (k : Kind) :
    (∀ p, ¬ p → Clean k (head k p)) ∧ (∀ f, Clean k f → ¬ seen k f) := by
  induction k with
  | star => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr i j a b =>
    constructor
    · intro p hp x hx
      exact b.1 _ (fun h => h.elim hp (a.2 x hx))
    · intro f hf
      exact b.2 _ (hf _ (a.1 False id))

private theorem mono (k : Kind) :
    (∀ p q : Prop, (p → q) → LEv k (head k p) (head k q)) ∧
    (∀ f g, LEv k f g → seen k f → seen k g) := by
  induction k with
  | star => exact ⟨fun _ _ h => h,fun _ _ h => h⟩
  | arr i j a b =>
    constructor
    · intro p q h x y r
      exact b.1 _ _ (Or.imp h (a.2 x y r))
    · intro f g r
      exact b.2 _ _ (r _ _ (a.1 False False id))

private theorem clean (ht : HasKind d t k) (ρ : KEnv Prop d)
    (env : ∀ {i j} (pos : d[i]? = some j), Clean j (lookup ρ pos)) :
    Clean k (interp_of_kind model ρ ht) := by
  induction ht with
  | var pos => rw [interp_var ρ pos]; exact env pos
  | arr a b left right =>
    rw [interp_arr ρ a b]
    exact fun h => Or.elim h (left ρ env) (right ρ env)
  | @all k _ _ a ih =>
    rw [interp_all ρ a]
    apply ih (.cons (head k False) ρ)
    intro i j pos
    cases i with
    | zero => cases pos; exact (pure k).1 False id
    | succ i => rw [lookup_succ (ρ := ρ) (i := i) pos (head k False)]; exact env pos
  | abs a ih =>
    rw [interp_abs ρ a]
    intro x hx
    apply ih (.cons x ρ)
    intro i j pos
    cases i with
    | zero => cases pos; exact hx
    | succ i => rw [lookup_succ (ρ := ρ) (i := i) pos x]; exact env pos
  | app f a ih left =>
    rw [interp_app ρ f a]
    exact ih ρ env _ (left ρ env)

private theorem related (ht : HasKind d t k) (ρ σ : KEnv Prop d)
    (env : ∀ {i j} (pos : d[i]? = some j), LEv j (lookup ρ pos) (lookup σ pos)) :
    LEv k (interp_of_kind model ρ ht) (interp_of_kind model σ ht) := by
  induction ht with
  | var pos => rw [interp_var ρ pos,interp_var σ pos]; exact env pos
  | arr a b left right =>
    rw [interp_arr ρ a b,interp_arr σ a b]
    exact Or.imp (left ρ σ env) (right ρ σ env)
  | @all k _ _ a ih =>
    rw [interp_all ρ a,interp_all σ a]
    apply ih (.cons (head k False) ρ) (.cons (head k False) σ)
    intro i j pos
    cases i with
    | zero => cases pos; exact (mono k).1 False False id
    | succ i =>
      rw [lookup_succ (ρ := ρ) (i := i) pos (head k False),
        lookup_succ (ρ := σ) (i := i) pos (head k False)]
      exact env pos
  | abs a ih =>
    rw [interp_abs ρ a,interp_abs σ a]
    intro x y r
    apply ih (.cons x ρ) (.cons y σ)
    intro i j pos
    cases i with
    | zero => cases pos; exact r
    | succ i =>
      rw [lookup_succ (ρ := ρ) (i := i) pos x,lookup_succ (ρ := σ) (i := i) pos y]
      exact env pos
  | app f a ih left =>
    rw [interp_app ρ f a,interp_app σ f a]
    exact ih ρ σ env _ _ (left ρ σ env)

private theorem split (hk : F1.FirstKind k) {f g : Sem Prop k} (h : LEv k f g) :
    Clean k f ∨ Full k g := by
  induction k with
  | star => exact Classical.or_iff_not_imp_left.mpr (fun hn => h (Classical.byContradiction hn))
  | arr i j _ ih =>
    cases i with
    | arr => cases hk.ok
    | star =>
      have fj : F1.FirstKind j := ⟨by simpa [F1.firstKind] using hk.ok⟩
      apply Classical.or_iff_not_imp_left.mpr
      intro bad y
      apply Classical.byContradiction
      intro miss
      apply bad
      intro x hx
      exact (ih fj (h x y (fun hx' => (hx hx').elim))).resolve_right miss

/- A neutral application preserves the mark of its head and the marks
of all its arguments. A constructor abstraction can ignore an argument,
so we use this observation only at normal applications. -/
private def Visible (k : Kind) (f : Sem Prop k) : Prop :=
  Full k f ∨ ∃ p, f = head k p

private theorem full_seen (k : Kind) {f : Sem Prop k} (h : Full k f) : seen k f := by
  induction k with
  | star => exact h
  | arr i j _ ih => exact ih (h (head i False))

private theorem head_seen (k : Kind) (p : Prop) : seen k (head k p) ↔ p := by
  induction k generalizing p with
  | star => exact Iff.rfl
  | arr i j _ ih =>
    exact (ih _).trans (or_iff_left_iff_imp.mpr
      (fun h => ((pure i).2 _ ((pure i).1 False id) h).elim))

private theorem push {f : Sem Prop (.arr i j)} (hf : Visible (.arr i j) f) (x : Sem Prop i) :
    Visible j (f x) ∧ (¬ seen j (f x) → ¬ seen (.arr i j) f ∧ ¬ seen i x) := by
  rcases hf with top | ⟨p,rfl⟩
  · exact ⟨Or.inl (top x),fun h => (h (full_seen j (top x))).elim⟩
  · refine ⟨Or.inr ⟨p ∨ seen i x,rfl⟩,?_⟩
    intro miss
    have h := mt (head_seen j (p ∨ seen i x)).mpr miss
    exact ⟨fun u => h (.inl ((head_seen _ p).mp u)),fun v => h (.inr v)⟩

private def Match (ρ : KEnv Prop d) (s r : Nat → Ty) : Prop :=
  ∀ {i k} (pos : d[i]? = some k), Visible k (lookup ρ pos) ∧
    (¬ seen k (lookup ρ pos) → s i = r i)

private theorem extend (h : Match ρ s r) (k : Kind) :
    Match (.cons (head k False) ρ) (liftSub s) (liftSub r) := by
  intro i j pos
  cases i with
  | zero => cases pos; exact ⟨Or.inr ⟨False,rfl⟩,fun _ => rfl⟩
  | succ i =>
    rw [lookup_succ (ρ := ρ) (i := i) pos (head k False)]
    exact ⟨(h pos).1,fun m => congrArg (Ty.rename Nat.succ) ((h pos).2 m)⟩

private theorem both_eq (op : Ty → Ty → Ty) {a b x y} (l : a = x) (u : b = y) :
    op a b = op x y := congr (congrArg op l) u

private theorem unchanged (ht : HasKind d t k) (nt : BetaNormal t)
    (ρ : KEnv Prop d) (env : Match ρ s r) :
    (¬ seen k (interp_of_kind model ρ ht) → t.subst s = t.subst r) ∧
    ((∀ q b, t ≠ .abs q b) → Visible k (interp_of_kind model ρ ht)) := by
  induction ht generalizing s r with
  | var pos =>
    rw [interp_var ρ pos]
    exact ⟨(env pos).2,fun _ => (env pos).1⟩
  | arr a b l u =>
    cases nt with
    | arr na nb =>
      rw [interp_arr ρ a b]
      refine ⟨fun h => both_eq Ty.arr ((l na ρ env).1 (fun p => h (Or.inl p)))
        ((u nb ρ env).1 (fun p => h (Or.inr p))),?_⟩
      exact fun _ => Or.inr ⟨_,rfl⟩
  | @all k _ _ a ih =>
    cases nt with
    | all na =>
      rw [interp_all ρ a]
      exact ⟨fun h => congrArg (Ty.all k) ((ih na _ (extend env k)).1 h),
        fun _ => Or.inr ⟨_,rfl⟩⟩
  | @abs k _ _ _ a ih =>
    cases nt with
    | abs na =>
      rw [interp_abs ρ a]
      exact ⟨fun h => congrArg (Ty.abs k) ((ih na _ (extend env k)).1 h),
        fun h => (h _ _ rfl).elim⟩
  | app f a ih l =>
    cases nt with
    | app nf na ne =>
      rw [interp_app ρ f a]
      have both := push ((ih nf ρ env).2 ne) (interp_of_kind model ρ a)
      exact ⟨fun h => both_eq Ty.app ((ih nf ρ env).1 (both.2 h).1)
        ((l na ρ env).1 (both.2 h).2),fun _ => both.1⟩

/-- A type ignores the marked variables if substitutions agreeing
everywhere else always give convertible types. This includes variables
written in arguments erased by type-level beta reduction. -/
def Ignores (mark : Nat → Prop) (t : Ty) :=
  ∀ s r : Nat → Ty, (∀ i, ¬ mark i → s i = r i) → Conv (t.subst s) (t.subst r)

theorem Ignores.conv (h : Ignores mark t) (cv : Conv t u) : Ignores mark u := by
  intro s r agree
  exact (Rigid.raw_sub cv s).sym.trans ((h s r agree).trans (Rigid.raw_sub cv r))

theorem closed (h : F1.HasKind [] t k) : Ignores mark t := by
  intro s r _
  rw [Shared.closed_sub h, Shared.closed_sub h]
  exact .refl

private def vars : (d : List Kind) → (Nat → Prop) → KEnv Prop d
  | [], _ => .nil
  | k :: d, p => .cons (head k (p 0)) (vars d (fun i => p (i+1)))

private theorem value (p : Nat → Prop) {i : Nat} (pos : d[i]? = some k) :
    lookup (vars d p) pos = head k (p i) := by
  induction d generalizing p i with
  | nil => simp at pos
  | cons j d ih =>
    cases i with
    | zero => cases pos; rfl
    | succ i =>
      simp only [List.getElem?_cons_succ] at pos
      rw [vars,lookup_succ (i := i) pos]
      exact ih _ pos

private theorem independent (ht : HasKind d t .star) (ρ : KEnv Prop d)
    (no : ¬ seen .star (interp_of_kind model ρ ht))
    (ok : ∀ s r, (∀ i, ¬ p i → s i = r i) → Match ρ s r) :
    Ignores p t := by
  intro s r agree
  let n := ConversionKeys.key ht
  have kn := LocalKinding.key_kind ht
  have eq := interp_conv (M := model) ht kn n.property.2 ρ
  rw [eq] at no
  have same := (unchanged kn n.property.1 ρ (ok s r agree)).1 no
  apply (Rigid.raw_sub n.property.2 s).trans
  rw [same]
  exact (Rigid.raw_sub n.property.2 r).sym

/-- For the reverse implication use two copies of the kind context.
Move just the marked variables to unmarked slots in the first copy.
Invariance under this renaming already forces the mark to be absent. -/
private theorem silence (ht : HasKind d t .star) (h : Ignores p t) :
    ¬ seen .star (interp_of_kind model (vars d p) ht) := by
  classical
  let ρ := vars (d ++ d) (fun i => d.length ≤ i ∧ p (i - d.length))
  let r := fun i => d.length + i
  let s := fun i => if p i then i else r i
  have kr : ∀ {i k}, d[i]? = some k → (d ++ d)[r i]? = some k := by
    intro i k pos
    simpa [r,List.getElem?_append] using pos
  have ks : ∀ {i k}, d[i]? = some k → (d ++ d)[s i]? = some k := by
    intro i k pos
    have hi := (List.getElem?_eq_some_iff.mp pos).1
    by_cases hp : p i
    · simpa [s,hp,List.getElem?_append,hi] using pos
    · simpa only [s,if_neg hp] using kr pos
  have cv := h (fun i => .var (r i)) (fun i => .var (s i))
    (by intro i hn; simp [s,hn])
  rw [substVarRename,substVarRename] at cv
  have eq := interp_conv (M := model) (ProducersSyntax.omega_rename ht kr)
    (ProducersSyntax.omega_rename ht ks) cv ρ
  have keep : ∀ {i k} (pos : d[i]? = some k),
      lookup ρ (kr pos) = lookup (vars d p) pos := by
    intro i k pos
    rw [value _ (kr pos),value p pos]
    simp [r]
  have drop : ∀ {i k} (pos : d[i]? = some k),
      lookup ρ (ks pos) = lookup (vars d (fun _ => False)) pos := by
    intro i k pos
    have hi := (List.getElem?_eq_some_iff.mp pos).1
    rw [value _ (ks pos),value _ pos]
    by_cases hp : p i <;> simp [s,r,hp,Nat.not_le.mpr hi]
  rw [interp_rename ht r _ ρ kr keep,interp_rename ht s _ ρ ks drop] at eq
  rw [eq]
  apply clean ht
  intro i j pos
  rw [value _ pos]
  exact (pure j).1 False id

private theorem necessary (ht : HasKind d t .star) (h : ¬ Ignores p t) :
    seen .star (interp_of_kind model (vars d p) ht) := by
  apply Classical.byContradiction
  intro no
  apply h
  apply independent ht _ no
  intro s r agree i j pos
  rw [value p pos]
  exact ⟨Or.inr ⟨_,rfl⟩,fun miss => agree i (mt (head_seen _ _).mpr miss)⟩

/-- Two expressions use just one shared first-order variable. If, on a
single use, some variables affect the first answer but not the second,
then *no* substitution can change the second expression. -/
theorem constant_of_mismatch (hk : F1.FirstKind k) (ha : HasKind [k] a .star)
    (hb : HasKind [k] b .star) (ks : SubKinds [k] d s)
    (left : ¬ Ignores mark (a.subst s)) (right : Ignores mark (b.subst s)) :
    Ignores (fun _ => True) b := by
  have h := ks (i := 0) (k := k) rfl
  let f := interp_of_kind model (vars d mark) h
  let ρ : KEnv Prop [k] := .cons f .nil
  have ag : Agrees model ks ρ (vars d mark) := by
    intro i j pos
    cases i with
    | zero => cases pos; rfl
    | succ i => simp at pos
  have rel : LEv k f f := by
    apply related
    intro i j pos
    rw [value mark pos]
    exact (mono j).1 _ _ id
  have top : Full k f := by
    apply (split hk rel).resolve_left
    intro good
    have no := clean ha ρ (by
      intro i j pos
      cases i with
      | zero => cases pos; exact good
      | succ i => simp at pos)
    have yes := necessary (LocalKinding.kind_subst ha ks) left
    rw [interp_subst ha ks ρ _ ag] at yes
    exact no yes
  have miss := silence (LocalKinding.kind_subst hb ks) right
  rw [interp_subst hb ks ρ _ ag] at miss
  apply independent hb ρ miss
  intro u v _ i j pos
  cases i with
  | zero =>
    cases pos
    exact ⟨Or.inl top,fun hn => (hn (full_seen k top)).elim⟩
  | succ i => simp at pos

theorem fixed (h : Ignores (fun _ => True) b) (s : Nat → Ty) : Conv b (b.subst s) := by
  have eq := h Ty.var s (by intro i no; exact (no trivial).elim)
  rwa [ConversionCore.tyIdentity] at eq

theorem live (i : Nat) : ¬ Ignores (fun _ => True) (.var i) := by
  intro h
  have bad : Conv (.var i) (.arr (.var 0) (.var 0)) :=
    fixed h (fun _ => .arr (.var 0) (.var 0))
  exact CallDichotomy.no_rigid .var (.arrow trivial bad.sym)

end FrontierResearch.Lowering.ProbeLiveSupport
