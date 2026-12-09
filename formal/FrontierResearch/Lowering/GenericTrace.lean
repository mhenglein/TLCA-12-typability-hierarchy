import FrontierResearch.Lowering.GenericInterface
import FrontierResearch.Lowering.SchemeIntro
import FrontierResearch.Lowering.OmegaTrace

/-! A source trace carries the chosen interface at every occurrence of a bound
term variable. A call can specialize the inputs of a family in the domain
and result of the same function without changing their reserved slots. -/
namespace FrontierResearch.Lowering.GenericTrace

open Problem5 Problem5.Omega OmegaTrace FiniteClients LocalKinding LocalProjection GenericInterface

def targets (env : List Form) := env.map Form.target

def applyForms : Form → Form → Option Form
  | .arr dom cod, arg => if dom.target = arg.target then some cod else none
  | _, _ => none

theorem apply_sound (hf : F1.HasType d g f fn.target) (hu : F1.HasType d g u arg.target)
    (ok : applyForms fn arg = some out) : F1.HasType d g (.app f u) out.target := by
  cases fn <;> simp only [applyForms] at ok
  case arr a b =>
    split at ok
    next eq => cases ok; exact .app hf (eq ▸ hu)
    next => contradiction
  all_goals contradiction

def specialize (ha : HasKind d a q) : Form → Option Form
  | .all k b => if k = q then some (b.sub (oneSub a) (oneSub (ofKind ha).target)) else none
  | .family v e => if q = Finite.highKind then some (instanceForm d a v e) else none
  | _ => none

theorem specialize_sound (ha : HasKind d a q) (ht : F1.HasType (d.map cut) g m c.target)
    (ok : specialize ha c = some out) : F1.HasType (d.map cut) g m out.target := by
  cases c <;> simp only [specialize] at ok
  case all k b =>
    split at ok
    next eq =>
      cases eq
      cases ok
      rw [Form.target_sub]
      exact .inst ht (ofKind_kind ha)
    next => contradiction
  case family v e =>
    split at ok
    next => cases ok; exact instance_typing v e ht _
    next => contradiction
  all_goals contradiction

def introFamily (env : List Form) (m : Term) (z : TransportFamilyRead.Family d) : Bool :=
  SchemeIntro.checkAt (List.replicate z.inputs.length .star ++ d.map cut)
    ((targets env).map (FiniteClients.renameDepth z.inputs.length)) m (z.pattern.first z.inputs 0)

theorem introFamily_sound (z : TransportFamilyRead.Family d) (ok : introFamily env m z = true) :
    F1.HasType (d.map cut) (targets env) m (Form.family z.inputs.get z.pattern).target :=
  Producers.generalize_many z.inputs.length (SchemeIntro.checkAt_sound ok)

def generalize (q : Kind) (env : List Form) (m : Term) (hk : HasKind d a .star)
    (child : Unit → Option Form) : Option Form :=
  match TransportFamilyRead.recover hk with
  | some z => if introFamily env m z then some (.family z.inputs.get z.pattern)
              else (child ()).map (.all q)
  | none => (child ()).map (.all q)

def run : {d : List Kind} → {g : List Ty} → {m : Term} → {a : Ty} →
    Trace d g m a → List Form → Option Form
  | _, _, _, _, @Trace.var _ i _ _ _ _, env => env[i]?
  | _, _, _, _, .lam ha t, env => (run t (ofKind ha :: env)).map (.arr (ofKind ha))
  | _, _, _, _, .app f u, env => do applyForms (← run f env) (← run u env)
  | _, _, m, _, @Trace.gen q _ _ _ _ t, env =>
    generalize q env m (.all (proper t.typing)) (fun _ => run t (env.map Form.shift))
  | _, _, _, _, .inst t ha, env => (run t env).bind (specialize ha)
  | _, _, _, _, .conv t _ _, env => run t env

def EnvKind (d : List Kind) (env : List Form) :=
  ∀ c ∈ env, F1.HasKind (d.map cut) c.target .star

private theorem shift_env (h : EnvKind d env) (q : Kind) : EnvKind (q :: d) (env.map Form.shift) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Form.shift_target]
  exact Inhabitation.kind_rename_succ (h _ hb)

private theorem gen_sound {child : Unit → Option Form} (hk : HasKind d a .star)
    (ih : ∀ {b}, child () = some b → F1.HasType (cut q :: d.map cut)
      ((targets env).map (Ty.rename Nat.succ)) m b.target)
    (ok : generalize q env m hk child = some out) :
    F1.HasType (d.map cut) (targets env) m out.target := by
  have plain (h : (child ()).map (.all q) = some out) : F1.HasType (d.map cut) (targets env) m out.target := by
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .gen (ih hb)
  unfold generalize at ok
  split at ok
  next z _ =>
    split at ok
    next h => cases ok; exact introFamily_sound z h
    next => exact plain ok
  next => exact plain ok

theorem run_sound (t : Trace d g m a) (hk : EnvKind d env) (ok : run t env = some out) :
    F1.HasType (d.map cut) (targets env) m out.target := by
  induction t generalizing env out with
  | @var _ i _ _ look _ =>
    apply F1.HasType.var _ (hk out (List.mem_of_getElem? (i := i) (by exact ok)))
    simp only [targets, List.getElem?_map, show env[i]? = some out from ok, Option.map_some]
  | lam ha t ih =>
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ok
    apply F1.HasType.lam (ofKind_kind ha)
    apply ih (env := ofKind ha :: env) _ hb
    intro c hc
    rcases List.mem_cons.mp hc with rfl | there
    · exact ofKind_kind ha
    · exact hk _ there
  | app f u ihf ihu =>
    obtain ⟨fn,hf,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨arg,hu,yes⟩ := Option.bind_eq_some_iff.mp rest
    exact apply_sound (ihf hk hf) (ihu hk hu) yes
  | @gen q d m b g t ih =>
    apply gen_sound (.all (proper t.typing)) _ ok
    intro c hc
    have lifted := ih (shift_env hk q) hc
    simpa [targets, List.map_map, Function.comp_def, Form.shift_target] using lifted
  | inst t ha ih =>
    obtain ⟨c,ht,yes⟩ := Option.bind_eq_some_iff.mp ok
    exact specialize_sound ha (ih hk ht) yes
  | conv t _ _ ih => exact ih hk ok

/-- The caller supplies only a source typing tree. All variable declarations
and all target witnesses are computed. -/
def check (t : Trace d g m a) := run t (g.map (inspect d))

theorem lower (t : Trace d g m a) (ok : check t = some out) :
    F1.HasType (d.map cut) (targets (g.map (inspect d))) m out.target := by
  apply run_sound t _ ok
  intro c hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
  exact inspect_kind _ _

theorem typable (t : Trace d g m a) (ok : check t = some out) : F1.Typable m := by
  have first (xs : List Kind) : F1.FirstContext (xs.map cut) := by
    induction xs with
    | nil => trivial
    | cons k _ ih => exact ⟨cutFirst k, ih⟩
  refine ⟨_,_,_,first d,?_,lower t ok⟩
  intro a ha
  obtain ⟨_,hm,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact inspect_kind _ _

end FrontierResearch.Lowering.GenericTrace
