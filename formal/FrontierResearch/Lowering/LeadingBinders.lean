import FrontierResearch.Lowering.FreeArgumentDemands
import FrontierResearch.Lowering.BareIdentity

/-! Exposing the unapplied parameters of a head redex. The context
permutation keeps the declaration shared by all copies of the operand. -/
namespace FrontierResearch.Lowering.LeadingBinders

open Problem5 Problem5.Omega Subject LinearExpansion SubjectPreservation
open CriticalDemands SingleRedex

/-- Wrap a body in k term abstractions. De Bruijn index k then denotes x
in the enclosing term λx.λy₁ … λyₖ.b. -/
def bind : Nat → Term → Term
  | 0, b => b
  | k+1, b => .lam (bind k b)

/-- Move x to index zero, leaving the order of every other variable intact. -/
def front (k i : Nat) : Nat := if i = k then 0 else eraseRen k i + 1

def exposed (k : Nat) (b : Term) : Term := rename (front k) b

def opened (k : Nat) (b u : Term) : Term :=
  .app (.lam (exposed k b)) (liftOperand k u)

private abbrev bot := FreeHeadLowering.bottom

private theorem bot_kind : F1.HasKind d bot .star := .all (.var rfl)

private theorem env_wf (n : Nat) : WellFormed d (context n) :=
  fun _ h => (List.mem_replicate.mp h).2 ▸ bot_kind

private theorem insert_at_prefix (pre : List Ty) (p : Ty) (g : List Ty) :
    insertAt pre.length p (pre ++ g) = pre ++ p :: g := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [insertAt, ih]

private theorem return_body (pre : List Ty)
    (typed : F1.HasType d (p :: (pre ++ g)) (exposed pre.length b) t) :
    F1.HasType d (pre ++ p :: g) b t := by
  apply PolymorphicExpansion.unrename typed b (front pre.length) _ rfl
  intro i _ a look
  rw [← insert_at_prefix]
  by_cases eq : i = pre.length
  · subst i
    simp [front] at look
    cases look
    exact insert_self (by simp)
  · exact insert_lookup (by simpa [front, eq] using look) eq

private def bottomArrows : Nat → Ty → Ty
  | 0, t => t
  | k+1, t => .arr bot (bottomArrows k t)

private theorem bind_exact (k : Nat) (h : F1.HasType d (context k ++ g) b t) :
    F1.HasType d g (bind k b) (bottomArrows k t) := by
  induction k generalizing g with
  | zero => exact h
  | succ k ih =>
    have shape : context (k+1) = context k ++ [bot] := List.replicate_succ' ..
    exact .lam bot_kind (ih (g := bot :: g) (by simpa [shape] using h))

private theorem unshift_arg (pre : List Ty)
    (typed : F1.HasType d (pre ++ g) (liftOperand pre.length u) t) :
    F1.HasType d g u t := by
  induction pre with
  | nil => exact typed
  | cons a pre ih => exact ih (PolymorphicExpansion.drop_head typed)

/-- An F₁ typing of the open call gives a typing of the original raw term.
Its result may change because the k parameters regain their lambdas. -/
theorem rebind (h : F1.Typable (opened k b u)) : F1.Typable (.app (.lam (bind k b)) u) := by
  let n := freeWidth (opened k b u)
  obtain ⟨t, typed⟩ := CriticalHead.common_context (n := k+n) h (by dsimp [n]; omega)
  change F1.HasType [] (context (k+n)) (opened k b u) t at typed
  have split : ∀ j, context (j+n) = context j ++ context n := by
    intro j
    induction j with
    | zero => simp [context]
    | succ j ih => simpa only [Nat.succ_add, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using ih
  rw [split k] at typed
  obtain ⟨p, _, hf, hu⟩ := SpliceFirst.app_parts typed rfl
  obtain ⟨q, s, body, dom, _⟩ := F1Abstraction.arrow_view hf
  have width : (context k).length = k := List.length_replicate
  have body' := return_body (pre := context k) (b := b) (by simpa only [width] using body)
  have hb := bind_exact k body'
  have arg' := unshift_arg (pre := context k) (u := u) (by simpa only [width] using hu)
  have arg := F1.HasType.conv arg' dom (F1.conv_wellKinded dom).2
  exact ⟨[], context n, _, trivial, env_wf n, .app (.lam (F1.conv_wellKinded dom).2 hb) arg⟩


private theorem peel (h : F1.HasType d g m t) (eq : m = .lam b) (wf : WellFormed d g) :
    ∃ s, F1.HasType d (bot :: g) b s := by
  induction h generalizing b with
  | var | app => cases eq
  | @lam d a g v t ka hb _ =>
    cases eq
    have ren : TypedSub d (a :: g) (bot :: g) (fun i => Term.var (id i)) := by
      intro i z look
      cases i with
      | zero => cases look; exact .inst (.var rfl bot_kind) ka
      | succ i => exact .var look (wf _ (List.mem_of_getElem? (l := g) look))
    have typed := typing_subst hb (PolymorphicExpansion.well_cons ka wf) ren
    rw [VariableSpine.subst_vars, rename_id] at typed
    exact ⟨_, typed⟩
  | @gen q d g m t fk hb ih =>
    obtain ⟨s, hs⟩ := ih eq (PolymorphicExpansion.well_shift wf q)
    exact ⟨_, F1.HasType.gen (b := s) (by simpa [bot, FreeHeadLowering.bottom] using hs)⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih eq wf

private theorem peel_all (k : Nat) (typed : F1.HasType d g (bind k b) t) (wf : WellFormed d g) :
    ∃ s, F1.HasType d (context k ++ g) b s := by
  induction k generalizing g t with
  | zero => exact ⟨_, typed⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := peel typed rfl wf
    obtain ⟨v, hv⟩ := ih hs (PolymorphicExpansion.well_cons bot_kind wf)
    have shape : context (k+1) = context k ++ [bot] := List.replicate_succ' ..
    exact ⟨v, by simpa [shape] using hv⟩

private theorem drop_lookup (pre : List Ty) (i : Nat) (ne : i ≠ pre.length)
    (look : (pre ++ p :: g)[i]? = some a) : (pre ++ g)[eraseRen pre.length i]? = some a := by
  induction pre generalizing i with
  | nil => cases i with | zero => exact (ne rfl).elim | succ i => exact look
  | cons v pre ih =>
    cases i with
    | zero => exact look
    | succ i => exact ih i (fun eq => ne (congrArg Nat.succ eq)) look

/-- Look up the same declaration after moving x across the chosen prefix. -/
theorem front_lookup (pre : List Ty) {p : Ty} {g : List Ty} {i : Nat} {a : Ty}
    (look : (pre ++ p :: g)[i]? = some a) :
    (p :: (pre ++ g))[front pre.length i]? = some a := by
  by_cases eq : i = pre.length
  · subst i
    simpa [front] using look
  · simpa [front, eq] using drop_lookup pre i eq look

private theorem open_body (pre : List Ty) (typed : F1.HasType d (pre ++ p :: g) b t) :
    F1.HasType d (p :: (pre ++ g)) (exposed pre.length b) t :=
  typing_rename typed (front pre.length) (front_lookup pre)

private theorem shift_arg (pre : List Ty) (h : F1.HasType d g u t) :
    F1.HasType d (pre ++ g) (liftOperand pre.length u) t := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact typing_weaken_head ih a

/-- Opening the k lambdas and closing them again characterizes raw F₁
typability. All occurrences of x keep the same declaration in either direction. -/
theorem typable_iff : F1.Typable (.app (.lam (bind k b)) u) ↔ F1.Typable (opened k b u) := by
  refine ⟨?_, rebind⟩
  rintro ⟨d,g,t,first,wf,h⟩
  obtain ⟨p, _, hf, hu⟩ := SpliceFirst.app_parts h rfl
  obtain ⟨q, _, hb, dom, _⟩ := F1Abstraction.arrow_view hf
  have kq := (F1.conv_wellKinded dom).2
  obtain ⟨s, body⟩ := peel_all k hb (PolymorphicExpansion.well_cons kq wf)
  have width : (context k).length = k := List.length_replicate
  have body' := open_body (context k) body
  have arg := shift_arg (context k) (.conv hu dom kq)
  refine ⟨d, context k ++ g, s, first, ?_, ?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (env_wf k a) (wf a)
  · simpa only [width, opened] using F1.HasType.app (.lam kq body') arg

private theorem subst_bind (j k : Nat) (b u : Term) :
    subst (eraseSub j (liftOperand j u)) (bind k b) =
      bind k (subst (eraseSub (j+k) (liftOperand (j+k) u)) b) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [bind, subst, eraseSub_lift]
    change Term.lam (subst (eraseSub (j+1) (liftOperand (j+1) u)) (bind k b)) = _
    rw [ih, show j+1+k = j+(k+1) by omega]

/-- Contracting first leaves exactly the open call's contractum under k lambdas.
This equation also covers operands with free variables. -/
theorem contract (k : Nat) (b u : Term) :
    inst (bind k b) u = bind k (inst (exposed k b) (liftOperand k u)) := by
  unfold inst exposed
  rw [← eraseSub_zero u]
  change subst (eraseSub 0 (liftOperand 0 u)) (bind k b) = _
  rw [subst_bind, Nat.zero_add, TermCandidates.subst_rename]
  congr 2
  funext i
  by_cases eq : i = k <;> simp [front, eraseSub, one, eq]

private theorem strip (k : Nat) (h : F1.Typable (bind k b)) : F1.Typable b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (FixedResultReduction.body_typable h)

private theorem shift_typable (k : Nat) (h : F1.Typable u) : F1.Typable (liftOperand k u) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨d,g,t,first,wf,typed⟩ := ih
    exact ⟨d,bot :: g,t,first,PolymorphicExpansion.well_cons bot_kind wf,typing_weaken_head typed bot⟩

/-- Direct arguments to any of the k exposed parameters can now be removed
from the shared-type test. Other uses may request one type in total. -/
theorem restore (bound : FreeArgumentDemands.count 0 (exposed k b) ≤ 1)
    (red : F1.Typable (inst (bind k b) u)) (arg : F1.Typable u) :
    F1.Typable (.app (.lam (bind k b)) u) := by
  apply rebind (k := k)
  rw [contract] at red
  exact (FreeArgumentDemands.typable_iff (vs := []) bound).mpr ⟨strip k red, shift_typable k arg⟩

private theorem shift_identity (k : Nat) : liftOperand k Term.identity = Term.identity := by
  induction k with
  | zero => rfl
  | succ k ih => rw [liftOperand, ih]; rfl

/-- For the identity, called occurrences also disappear from the test. -/
theorem restore_identity (bound : BareIdentity.requiredCount 0 (exposed k b) ≤ 1)
    (red : F1.Typable (inst (bind k b) Term.identity)) :
    F1.Typable (.app (.lam (bind k b)) Term.identity) := by
  apply rebind (k := k)
  rw [contract, shift_identity] at red
  have h := strip k red
  obtain ⟨t, typed⟩ := CriticalHead.common_context h (Nat.le_refl _)
  unfold opened
  rw [shift_identity]
  exact ⟨[], _, t, trivial, env_wf _, BareIdentity.restore_required (vs := []) trivial bound typed⟩


/-- In a critical head without trailing arguments, freely choosable local
parameters may be counted just like free functions. -/
theorem critical_two (c : CriticalHead.Critical (.app (.lam (bind k b)) u)) :
    2 ≤ FreeArgumentDemands.count 0 (exposed k b) := by
  apply Classical.byContradiction
  intro low
  have red := c.smaller _ (.step (.beta (bind k b) u))
  exact c.fails (restore (by omega) red (CriticalHead.Critical.operand (vs := []) c))

theorem critical_two_identity (c : CriticalHead.Critical (.app (.lam (bind k b)) Term.identity)) :
    2 ≤ BareIdentity.requiredCount 0 (exposed k b) := by
  apply Classical.byContradiction
  intro low
  exact c.fails (restore_identity (by omega) (c.smaller _ (.step (.beta _ _))))


private theorem supply (vs : List Term) (h : F1.HasType d g f (bottomArrows vs.length t))
    (args : ∀ v ∈ vs, F1.HasType d g v bot) : F1.HasType d g (Splice.apps f vs) t := by
  induction vs generalizing f with
  | nil => exact h
  | cons v vs ih => exact ih (.app h (args v (by simp))) (fun w hw => args w (.tail _ hw))

private theorem from_open (h : F1.HasType d g m t) (raw : m = opened vs.length b u)
    (env : g = context vs.length ++ context n) (args : ∀ v ∈ vs, F1.HasType [] (context n) v bot) :
    F1.HasType d (context n) (Splice.apps (.app (.lam (bind vs.length b)) u) vs) t := by
  induction h with
  | var | lam => cases raw
  | @app d g f a t v hf hu _ _ =>
    subst g
    cases raw
    obtain ⟨q,s,body,dom,cod⟩ := F1Abstraction.arrow_view hf
    have width : (context vs.length).length = vs.length := List.length_replicate
    have original := return_body (pre := context vs.length) (b := b) (by simpa only [width] using body)
    have arg := unshift_arg (pre := context vs.length) (u := u) (by simpa only [width] using hu)
    have kq := (F1.conv_wellKinded dom).2
    exact supply vs (.app (.lam kq (bind_exact _ (.conv original cod (F1.conv_wellKinded cod).2))) (.conv arg dom kq))
      (fun v hv => CriticalHead.empty_to_kinds (args v hv))
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using ih raw (by simp [env, context, FreeHeadLowering.bottom])
  | inst _ hk ih => exact .inst (ih raw env) hk
  | conv _ cv hk ih => exact .conv (ih raw env) cv hk

/-- If one parameter was opened for each supplied argument, the original
application can keep the open derivation's exact result and kind context.
Each actual argument must have a bottom typing in the outer uniform context. -/
theorem supply_exact (openTyping : F1.HasType d (context vs.length ++ context n) (opened vs.length b u) t)
    (args : ∀ v ∈ vs, F1.HasType [] (context n) v FreeHeadLowering.bottom) :
    F1.HasType d (context n) (Splice.apps (.app (.lam (bind vs.length b)) u) vs) t :=
  from_open openTyping rfl rfl args

end FrontierResearch.Lowering.LeadingBinders
