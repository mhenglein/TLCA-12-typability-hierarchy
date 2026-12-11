import FrontierResearch.Lowering.CanonicalCuts

/-! Naturality of a whole operation and its children. A substitution can
replace proper ambient variables freely. Higher-kind free heads stay rigid. -/
namespace FrontierResearch.Lowering.CanonicalCutSubstitution
open Problem5 Problem5.Omega FiniteClients CanonicalCuts

def reindex (r : Nat → Nat) : Operation → Operation
  | .hole => .hole
  | .outer i => .outer (r i)
  | .bound i => .bound i
  | .arr l h => .arr (reindex r l) (reindex r h)
  | .app l h => .app (reindex r l) (reindex r h)
  | .all k b => .all k (reindex r b)
  | .abs k b => .abs k (reindex r b)

theorem reindex_id (op : Operation) : reindex id op = op := by
  induction op <;> simp_all [reindex]

theorem reindex_arity (r : Nat → Nat) (op : Operation) : (reindex r op).arity = op.arity := by
  induction op <;> simp_all [reindex,Operation.arity]

def transport (r : Nat → Nat) (s : Nat → Ty) (p : Plan) : Plan where
  operation := reindex r p.operation
  children := p.children.map (Ty.subst s)
  complete := by simp [p.complete,reindex_arity]

private theorem eqPlan {a b : Plan} (op : a.operation = b.operation) (xs : a.children = b.children) :
    a = b := by cases a; cases b; simp_all

private theorem moveArr (r : Nat → Nat) (s : Nat → Ty) (a b : Plan) :
    transport r s (Plan.arr a b) = Plan.arr (transport r s a) (transport r s b) :=
  eqPlan rfl List.map_append

private theorem moveApp (r : Nat → Nat) (s : Nat → Ty) (a b : Plan) :
    transport r s (Plan.app a b) = Plan.app (transport r s a) (transport r s b) :=
  eqPlan rfl List.map_append

private theorem as_if (flag : Bool) (locals d : List Kind) (t : Ty) :
    extractAt flag locals d t =
      if flag = true ∧ ProperCut.eligible locals d t = true then Plan.cut (canonical locals t)
      else extractAt false locals d t := by
  cases t <;> simp only [extractAt,Bool.false_eq_true,false_and,if_false]

private theorem step (hk : HasKind (locals ++ d) t k) {flag : Bool}
    (valid : LocalSubstitution.Valid d e s)
    (descend : ¬ (flag = true ∧ ProperCut.eligible locals d t = true) →
      extractAt false locals e (t.subst (liftSubN locals.length s)) =
        transport r s (extractAt false locals d t)) :
    extractAt flag locals e (t.subst (liftSubN locals.length s)) =
        transport r s (extractAt flag locals d t) := by
  rw [as_if flag locals e,as_if flag locals d,ProperCut.eligible_subst hk valid]
  split
  · rename_i cut
    have movable := (Bool.and_eq_true_iff.mp cut.2).2
    have child := ProperCut.extract_subst hk movable s
    exact eqPlan rfl (congrArg (fun x => [x]) child)
  · exact descend ‹_›

private theorem underLocal (s : Nat → Ty) (i n : Nat) (lt : i < n) :
    liftSubN n s i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [liftSubN,liftSub,ih i (by omega),Ty.rename]

/-- The optional root cut also covers a proper formal variable. When the
root cut is suppressed, a free variable at that root must itself be kept
as a variable. This is exactly where a tree compiler treats a formal
argument as a leaf. -/
theorem natural (flag : Bool) (hk : HasKind (locals ++ d) t k)
    (valid : LocalSubstitution.Valid d e s)
    (rigid : ∀ {i j}, d[i]? = some j → j ≠ .star → s i = .var (r i))
    (root : flag = true ∨ ∀ i, t = .var (locals.length + i) → s i = .var (r i)) :
    extractAt flag locals e (t.subst (liftSubN locals.length s)) =
        transport r s (extractAt flag locals d t) := by
  induction t generalizing locals k flag with
  | var i =>
    apply step hk valid
    intro no
    by_cases near : i < locals.length
    · simp only [Ty.subst,underLocal s i locals.length near,extractAt,Bool.false_eq_true,
        false_and,if_false,near]
      rfl
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt near)
      have lk : d[j]? = some k := by cases hk with | var h => simpa [List.getElem?_append] using h
      have same : s j = .var (r j) := by
        rcases root with on | kept
        · by_cases proper : k = .star
          · have ok : ProperCut.eligible locals d (.var (locals.length + j)) = true := by
              simp [ProperCut.eligible,ProducersReadback.infer_iff.mpr hk,proper,
                ProperCut.movable,ProperCut.allFree]
            exact False.elim (no ⟨on,ok⟩)
          · exact rigid lk proper
        · exact kept j rfl
      have far : ¬locals.length + r j < locals.length := by omega
      simp [Ty.subst,liftSubN_at,BinderMaps.shift_eq,same,Ty.rename,extractAt,near,far,
        transport,reindex,Plan.outer]
  | arr l h il ih =>
    apply step hk valid; intro _
    cases hk with
    | arr kl kh =>
      simp only [Ty.subst,extractAt,Bool.false_eq_true,false_and,if_false,moveArr]
      rw [il true kl (.inl rfl),ih true kh (.inl rfl)]
  | app f a ihf iha =>
    apply step hk valid; intro _
    cases hk with
    | app kf ka =>
      simp only [Ty.subst,extractAt,Bool.false_eq_true,false_and,if_false,moveApp]
      rw [ihf true kf (.inl rfl),iha true ka (.inl rfl)]
  | all k b ih =>
    apply step hk valid; intro _
    cases hk with
    | all kb =>
      have sub := ih (locals := k :: locals) true kb (.inl rfl)
      exact congrArg (Plan.all k) sub
  | abs k b ih =>
    apply step hk valid; intro _
    cases hk with
    | abs kb =>
      have sub := ih (locals := k :: locals) true kb (.inl rfl)
      exact congrArg (Plan.abs k) sub

end FrontierResearch.Lowering.CanonicalCutSubstitution
