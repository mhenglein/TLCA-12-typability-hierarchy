import FrontierResearch.Lowering.ProbeSingleLoss

/-! Which variables can be called in a normal operand? Variables bound
outside the redex have fixed local declarations. The other declarations
can be chosen at bottom. -/
namespace FrontierResearch.Lowering.ProbeSingleLocal

open Problem5 Problem5.Omega Subject SubjectPreservation
open FixedOperator SingleRedex PolymorphicExpansion LinearExpansion
open FreeHeadLowering (bottom)
open ProbeSingleStep

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- A protected slot denotes a variable bound outside the redex but
inside the whole subject. An inner binder adds an unprotected slot. -/
def shift (p : Nat → Prop) : Nat → Prop
  | 0 => False
  | i+1 => p i

def passive (p : Nat → Prop) : Term → Prop
  | .var _ => True
  | .lam m => passive (shift p) m
  | .app f u => (∀ i, f = .var i → ¬ p i) ∧ passive p f ∧ passive p u

def Outside (p : Nat → Prop) (g : List Ty) :=
  ∀ i, i < g.length → ¬ p i → g[i]? = some bottom

/-- Protected variables can be passed as values. In every application
the ultimate head is free to accept any argument. -/
theorem normal (wf : WellFormed d g) (env : Outside p g) (bound : freeWidth v ≤ g.length)
    (nf : redexes v = 0) (ok : passive p v) :
    (∃ t, F1.HasType d g v t) ∧
    ((∀ a, v ≠ .lam a) → (∀ i, v = .var i → ¬ p i) → F1.HasType d g v bottom) := by
  induction v generalizing g p with
  | var i =>
    have lt : i < g.length := bound
    have slot := List.getElem?_eq_getElem lt
    exact ⟨⟨_,.var slot (wf _ (List.mem_of_getElem? slot))⟩,
      fun _ use => .var (env i lt (use i rfl)) kb⟩
  | lam v ih =>
    have more : Outside (shift p) (bottom :: g) := by
      intro i lt miss
      cases i with
      | zero => rfl
      | succ i => exact env i (Nat.lt_of_succ_lt_succ lt) miss
    have sz : freeWidth v ≤ (bottom :: g).length := by
      simp only [freeWidth,List.length_cons] at *
      omega
    obtain ⟨_,old⟩ := (ih (well_cons kb wf) more sz nf ok).1
    exact ⟨⟨_,.lam kb old⟩,fun ne => (ne _ rfl).elim⟩
  | app f u left right =>
    have notLam : ∀ a, f ≠ .lam a := by
      rintro a rfl
      change 1 + redexes (.lam a) + redexes u = 0 at nf
      omega
    unfold redexes at nf
    obtain ⟨op,l,r⟩ := ok
    have fn := (left wf env (Nat.max_le.mp bound).1 (by omega) l).2 notLam op
    obtain ⟨a,arg⟩ := (right wf env (Nat.max_le.mp bound).2 (by omega) r).1
    have out : F1.HasType d g (.app f u) bottom :=
      .app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
    exact ⟨⟨_,out⟩,fun _ _ => out⟩

/-- Pull a typing back to a variable of type bottom for every marked
copy. All other variables are just renamed. -/
private def Back (s : Nat → Term) (g e : List Ty) : Prop :=
  ∀ i, e[i]? = some bottom ∨ ∃ j, s i = .var j ∧ e[i]? = g[j]?

private theorem pullVar (h : F1.HasType d g m t) (rel : Back s g e)
    (eq : m = s i) : F1.HasType d e (.var i) t := by
  rcases rel i with pos | ⟨j,hit,same⟩
  · exact .inst (.var pos kb) (F1.Boundary.typing_is_proper h)
  rw [eq,hit] at h
  apply unrename h (.var i) (fun _ => j) e rfl
  intro l used a look
  simp only [occurrences] at used
  by_cases hl : l = i
  · subst l; exact same.trans look
  · simp [hl] at used

private theorem pull (h : F1.HasType d g m t) (rel : Back s g e)
    (eq : m = Subject.subst s b) : F1.HasType d e b t := by
  induction h generalizing e s b with
  | var look hk =>
    cases b with
    | var => exact pullVar (.var look hk) rel eq
    | app | lam => cases eq
  | lam hk old ih =>
    cases b with
    | var => exact pullVar (.lam hk old) rel eq
    | app => cases eq
    | lam b =>
      cases eq
      apply F1.HasType.lam hk
      apply ih (s := Subject.lift s) _ rfl
      intro i
      cases i with
      | zero => exact .inr ⟨0,rfl,rfl⟩
      | succ i =>
        rcases rel i with hit | ⟨j,hit,same⟩
        · exact .inl hit
        exact .inr ⟨j+1,by rw [Subject.lift,hit]; rfl,same⟩
  | app l r il ir =>
    cases b with
    | var => exact pullVar (.app l r) rel eq
    | lam => cases eq
    | app f u => cases eq; exact .app (il rel rfl) (ir rel rfl)
  | gen old ih =>
    apply F1.HasType.gen
    apply ih _ eq
    intro i
    rw [List.getElem?_map]
    rcases rel i with hit | ⟨j,hit,same⟩
    · exact .inl (by rw [hit]; rfl)
    exact .inr ⟨j,hit,by rw [List.getElem?_map,same]⟩
  | inst old k ih => exact .inst (ih rel eq) k
  | conv old cv k ih => exact .conv (ih rel eq) cv k

theorem bottom_restore (arg : F1.HasType d g v bottom)
    (typed : F1.HasType d g (inst b v) t) : F1.HasType d g (.app (.lam b) v) t := by
  apply F1.HasType.app _ arg
  apply F1.HasType.lam kb
  apply pull typed (s := Subject.one v) _ rfl
  intro i
  cases i with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨i,rfl,rfl⟩

/-- Number of surrounding term lambdas, excluding the contracted one. -/
inductive AtDepth (b v : Term) : Nat → Term → Term → Prop where
  | beta : AtDepth b v 0 (.app (.lam b) v) (inst b v)
  | lam : AtDepth b v k m n → AtDepth b v (k+1) (.lam m) (.lam n)
  | left : AtDepth b v k f g → AtDepth b v k (.app f u) (.app g u)
  | right : AtDepth b v k u w → AtDepth b v k (.app f u) (.app f w)

theorem AtDepth.hit (h : AtDepth b v k m n) : Hit b v m n := by
  induction h with
  | beta => exact .beta
  | lam _ ih => exact .lam ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem locate (h : Hit b v m n) : ∃ k, AtDepth b v k m n := by
  induction h with
  | beta => exact ⟨_,.beta⟩
  | lam _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.lam e⟩
  | left _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.left e⟩
  | right _ ih => obtain ⟨_,e⟩ := ih; exact ⟨_,.right e⟩

/-- Keep exactly the declarations at the local slots. -/
def BackAt (k : Nat) (m n : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → freeWidth m ≤ g.length → Outside (· < k) g →
    F1.HasType d g n t → F1.HasType d g m t

private theorem raised (env : Outside (· < k) g) :
    Outside (· < k) (g.map (Ty.rename Nat.succ)) := by
  intro i lt far
  rw [List.getElem?_map,env i (by simpa using lt) far]
  rfl

private theorem underLam (sub : BackAt (k+1) m n) : BackAt k (.lam m) (.lam n) := by
  intro d g t wf sz env h
  generalize eq : Term.lam n = z at h
  induction h with
  | var | app => cases eq
  | lam hk body _ =>
    cases eq
    apply F1.HasType.lam hk
    apply sub (well_cons hk wf) (by simp only [freeWidth,List.length_cons] at *; omega) _ body
    intro i lt far
    cases i with
    | zero => exact (far (Nat.zero_lt_succ _)).elim
    | succ i => exact env i (Nat.lt_of_succ_lt_succ lt) (by omega)
  | gen h ih => exact .gen (ih (well_shift wf _) (by simpa using sz) (raised env) eq)
  | inst h hk ih => exact .inst (ih wf sz env eq) hk
  | conv h cv hk ih => exact .conv (ih wf sz env eq) cv hk

private theorem underApp (l : BackAt k f g) (r : BackAt k u v) :
    BackAt k (.app f u) (.app g v) := by
  intro d ctx t wf sz env h
  generalize eq : Term.app g v = z at h
  induction h with
  | var | lam => cases eq
  | app fn arg _ _ =>
    cases eq
    exact .app (l wf (Nat.max_le.mp sz).1 env fn) (r wf (Nat.max_le.mp sz).2 env arg)
  | gen h ih => exact .gen (ih (well_shift wf _) (by simpa using sz) (raised env) eq)
  | inst h hk ih => exact .inst (ih wf sz env eq) hk
  | conv h cv hk ih => exact .conv (ih wf sz env eq) cv hk

private theorem liftAt (e : AtDepth b v k m n)
    (root : BackAt (k+j) (.app (.lam b) v) (inst b v)) : BackAt j m n := by
  induction e generalizing j with
  | beta => rw [Nat.zero_add] at root; exact @root
  | lam _ ih => apply underLam; apply ih; rwa [Nat.succ_add] at root
  | left _ ih => exact underApp (ih root) (fun _ _ _ h => h)
  | right _ ih => exact underApp (fun _ _ _ h => h) (ih root)

/-- A normal operand which calls no surrounding parameters can
always be reinserted if erased. If it is an application, any number
of uses can be restored with one declaration at bottom. -/
theorem restore (e : AtDepth b v k m n) (nf : redexes v = 0)
    (ok : passive (· < k) v)
    (choose : occurrences 0 b = 0 ∨ ∃ f u, v = .app f u) : BackAt 0 m n := by
  apply liftAt e
  intro d g t wf sz env typed
  have both := normal wf env (Nat.max_le.mp sz).2 nf ok
  rcases choose with zero | ⟨f,u,rfl⟩
  · obtain ⟨p,arg⟩ := both.1
    have raw : F1.HasType d g (Subject.subst (eraseSub 0 v) b) t := by
      simpa [inst,eraseSub_zero] using typed
    exact .app (.lam (F1.Boundary.typing_is_proper arg) (unused raw zero p)) arg
  exact bottom_restore (both.2 (by simp) (by simp)) typed

/-- A protected call is the only remaining alternative to duplicating
a lambda, when the operand is normal. -/
def Required (k : Nat) (b v : Term) :=
  ¬ passive (· < k) v ∨ (2 ≤ occurrences 0 b ∧ ∃ a, v = .lam a)

private theorem need (e : AtDepth b v k m n) (nf : redexes v = 0)
    (hard : Hard b v) (loss : ¬ BackAt 0 m n) : Required k b v := by
  by_cases ok : passive (· < k) v
  · right
    have ne : occurrences 0 b ≠ 0 := fun z => loss (restore e nf ok (.inl z))
    refine ⟨hard.2.resolve_right (fun h => ne h.1),?_⟩
    cases v with
    | var i => exact (hard.1 i rfl).elim
    | lam a => exact ⟨a,rfl⟩
    | app f u => exact (loss (restore e nf ok (.inr ⟨f,u,rfl⟩))).elim
  exact .inl ok

theorem critical (h : CriticalHead.Critical m) (e : AtDepth b v k m n)
    (nf : redexes v = 0) : Required k b v := by
  apply need e nf (ProbeSingleStep.critical h e.hit)
  intro back
  let ctx := List.replicate (max (freeWidth m) (freeWidth n)) bottom
  obtain ⟨_,ht⟩ := CriticalHead.common_context (h.smaller _ (.step e.hit.step))
    (Nat.le_max_right (freeWidth m) (freeWidth n))
  have wf : WellFormed [] ctx := by
    intro x mem
    rw [(List.mem_replicate.mp mem).2]
    exact kb
  have sz : freeWidth m ≤ ctx.length := by simp [ctx]; exact Nat.le_max_left _ _
  have env : Outside (· < 0) ctx := by
    intro i lt _
    simp [ctx] at lt
    simp [ctx,lt]
  exact h.fails ⟨[],ctx,_,trivial,wf,back wf sz env ht⟩

theorem last (h : ProbeSingleLoss.Last m) (e : AtDepth b v k m n)
    (nf : redexes v = 0) : Required k b v := by
  apply need e nf (h.hard e.hit)
  intro back
  obtain ⟨_,src,_⟩ := h.wide
  have sz := source_scope (F1.Embedding.hasType_embed src)
  obtain ⟨j,hj,_,typed,pair⟩ := h.afterStep _ e.hit.step
  exact h.fails ⟨j,hj,_,back (by simp [WellFormed]) sz (by simp [Outside]) typed,pair⟩

/-- Inspect all redexes. The local-call restriction needs only a
normal operand, even if the body of the redex contains further redexes. -/
def Restricted (m : Term) :=
  ∀ {b v k n}, AtDepth b v k m n → Hard b v ∧ (redexes v = 0 → Required k b v)

/-- An innermost test of the original statement for open and closed
terms. The premise on smaller terms includes the chosen reduct n. -/
theorem collapse_iff : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ b v k m n, AtDepth b v k m n → redexes b = 0 → redexes v = 0 →
      Restricted m → Omega.Typable m →
      (∀ z, CriticalHead.Below z m → F1.Typable z) → F1.Typable m := by
  constructor
  · exact fun all _ _ _ m _ _ _ _ _ src _ => all m src
  · intro solve
    apply ProbeSingleStep.collapse_iff.mpr
    intro b v m n hit nb nv all src sub
    obtain ⟨k,e⟩ := locate hit
    apply Classical.byContradiction
    intro bad
    have h : CriticalHead.Critical m := ⟨src,bad,sub⟩
    exact bad (solve _ _ _ _ _ e nb nv (fun a => ⟨all a.hit,critical h a⟩) src sub)

open ProbeSingleLoss ProbeSingleRedex ProbePadding

/-- The same restriction applies to the closed one-binder question. -/
theorem one_iff : (∀ b, One (.lam b)) ↔
    ∀ b x v k n, AtDepth x v k (.lam b) n → redexes x = 0 → redexes v = 0 →
      Restricted (.lam b) → ProbeSingle.allowed b = false →
      Fits [.star,.star] [] [] (.lam b) → (∀ u, Step (.lam b) u → Small u) →
      Small (.lam b) := by
  constructor
  · exact fun all b _ _ _ _ _ _ _ _ _ old _ => all b _ old
  · intro solve
    apply ProbeSingleLoss.one_iff.mpr
    intro b x v n hit nx nv all no typed sub
    obtain ⟨k,e⟩ := locate hit
    apply Classical.byContradiction
    intro bad
    have h : Last (.lam b) := ⟨typed,bad,sub⟩
    exact bad (solve _ _ _ _ _ e nx nv (fun a => ⟨all a.hit,last h a⟩) no typed sub)

end FrontierResearch.Lowering.ProbeSingleLocal
