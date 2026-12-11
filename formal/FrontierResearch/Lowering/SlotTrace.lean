import FrontierResearch.Lowering.BinaryPrograms

/-! Replay an actual Fω trace with first-order constructors as representatives.
The basis describes substitution on types only. It contains no term-typing
assumption. The application and instantiation cases use reflection to join
the representatives obtained from different parts of a source derivation. -/
namespace FrontierResearch.Lowering.SlotTrace

open Problem5 Problem5.Omega ConversionCore OmegaTrace

structure Basis where
  target : List Kind
  sub : Nat → Nat → Ty
  under : ∀ j, sub (j+1) = liftSub (sub j)
  reflect : ∀ (pre : List Kind) {k a b}, F1.HasKind (pre ++ target) a k →
    F1.HasKind (pre ++ target) b k →
    Conv (a.subst (sub pre.length)) (b.subst (sub pre.length)) → Conv a b

structure Represents (basis : Basis) (pre : List Kind) (low source : Ty) (k : Kind) : Prop where
  kind : F1.HasKind (pre ++ basis.target) low k
  compare : Conv (low.subst (basis.sub pre.length)) source

def Fits (basis : Basis) (pre : List Kind) (source : Ty) (k : Kind) : Prop :=
  ∃ low, Represents basis pre low source k

inductive Env (basis : Basis) (pre : List Kind) : List Ty → List Ty → Prop where
  | nil : Env basis pre [] []
  | cons : Represents basis pre t a .star → Env basis pre g e → Env basis pre (a :: g) (t :: e)

private theorem Env.lookup {i : Nat} (h : Env basis pre g e) (atSource : g[i]? = some a) :
    ∃ t, e[i]? = some t ∧ Represents basis pre t a .star := by
  induction h generalizing i with
  | nil => simp at atSource
  | cons rep _ ih =>
    cases i with
    | zero => cases atSource; exact ⟨_,rfl,rep⟩
    | succ i => exact ih atSource

private theorem Represents.shift (h : Represents basis pre t a k) (q : Kind) :
    Represents basis (q :: pre) (t.rename Nat.succ) (a.rename Nat.succ) k := by
  constructor
  · exact F1.Boundary.kind_rename h.kind (fun {_ _} look => look)
  · simp only [List.length_cons, basis.under, tySR]
    have e : (fun i => liftSub (basis.sub pre.length) (i+1)) =
        fun i => (basis.sub pre.length i).rename Nat.succ := rfl
    rw [e, ← tyRS]
    exact ConversionNormal.convRename h.compare Nat.succ

private theorem Env.shift (h : Env basis pre g e) (q : Kind) :
    Env basis (q :: pre) (g.map (Ty.rename Nat.succ)) (e.map (Ty.rename Nat.succ)) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (r.shift q) ih

private theorem Represents.arrow (x : Represents basis pre a A .star)
    (y : Represents basis pre b B .star) :
    Represents basis pre (.arr a b) (.arr A B) .star :=
  ⟨.arr x.kind y.kind,.arr x.compare y.compare⟩

private theorem Represents.forall_ [F1.FirstKind q] (h : Represents basis (q :: pre) b B .star) :
    Represents basis pre (.all q b) (.all q B) .star := by
  refine ⟨.all h.kind,.all ?_⟩
  simpa only [List.length_cons,basis.under] using h.compare

private theorem retype (b : Basis) (left : Represents b pre a A .star)
    (right : Represents b pre z A .star) (typed : F1.HasType (pre ++ b.target) e m a) :
    F1.HasType (pre ++ b.target) e m z :=
  .conv typed (ConversionReflection.reflect_conv left.kind right.kind
    (b.reflect pre left.kind right.kind (left.compare.trans right.compare.sym))) right.kind

/-- Only the source lambda domains, application results, and the types read at
ordinary instantiation need representatives. A raw conversion may pass through
any Fω type. All witnesses concern types, never a typing of the target term. -/
def Admits (basis : Basis) (pre : List Kind) (v : Trace D g m a) : Prop :=
  match v with
  | .var _ _ => True
  | @Trace.lam _ a _ _ _ _ v => Fits basis pre a .star ∧ Admits basis pre v
  | @Trace.app _ _ _ _ b _ f x => Fits basis pre b .star ∧ Admits basis pre f ∧ Admits basis pre x
  | @Trace.gen q _ _ _ _ v => F1.FirstKind q ∧ Admits basis (q :: pre) v
  | @Trace.inst _ _ _ q b a v _ =>
    Fits basis (q :: pre) b .star ∧ Fits basis pre a q ∧ Admits basis pre v
  | .conv v _ _ => Admits basis pre v

/-- Replay the six term rules. The environment assigns one declaration per
source variable and every occurrence of the variable uses that declaration. -/
theorem replay (v : Trace D g m a) (ad : Admits basis pre v) (env : Env basis pre g e) :
    ∃ t, Represents basis pre t a .star ∧ F1.HasType (pre ++ basis.target) e m t := by
  induction v generalizing pre e with
  | var atSource _ =>
    obtain ⟨t,lookup,rep⟩ := env.lookup atSource
    exact ⟨t,rep,.var lookup rep.kind⟩
  | lam _ _ ih =>
    obtain ⟨⟨a,ra⟩,ok⟩ := ad
    obtain ⟨b,rb,term⟩ := ih ok (env.cons ra)
    exact ⟨.arr a b,ra.arrow rb,.lam ra.kind term⟩
  | app _ _ ihf ihx =>
    obtain ⟨⟨b,rb⟩,af,ax⟩ := ad
    obtain ⟨f,rf,hf⟩ := ihf af env
    obtain ⟨x,rx,hx⟩ := ihx ax env
    exact ⟨b,rb,.app (retype basis rf (rx.arrow rb) hf) hx⟩
  | @gen q D g m a v ih =>
    obtain ⟨first,ok⟩ := ad
    letI : F1.FirstKind q := first
    obtain ⟨b,rb,term⟩ := ih ok (env.shift q)
    exact ⟨.all q b,rb.forall_,.gen term⟩
  | @inst D g m q B A v kA ih =>
    obtain ⟨⟨b,rb⟩,⟨a,ra⟩,ok⟩ := ad
    letI : F1.FirstKind q := F1.hasKind_first ra.kind
    obtain ⟨f,rf,hf⟩ := ih ok env
    refine ⟨instantiate b a,⟨F1.Boundary.kind_instantiate rb.kind ra.kind,?_⟩,
      .inst (retype basis rf rb.forall_ hf) ra.kind⟩
    rw [instSub, ← basis.under]
    exact LocalKinding.inst_congr rb.compare ra.compare
  | conv _ cv _ ih =>
    obtain ⟨t,rt,typed⟩ := ih ad env
    exact ⟨t,⟨rt.kind,rt.compare.trans cv⟩,typed⟩

private theorem make_env {g : List Ty} (fits : ∀ a ∈ g, Fits basis pre a .star) :
    ∃ e, Env basis pre g e ∧ ∀ a ∈ e, F1.HasKind (pre ++ basis.target) a .star := by
  induction g with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons a g ih =>
    obtain ⟨t,rep⟩ := fits a (List.mem_cons_self ..)
    obtain ⟨e,env,wf⟩ := ih (fun b hb => fits b (List.mem_cons_of_mem _ hb))
    refine ⟨t :: e,env.cons rep,fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | h
    · exact rep.kind
    · exact wf b h

/-- A represented source environment is enough for genuine existential
typability of an arbitrary open subject. No target term proof is supplied. -/
theorem open_typable (v : Trace D g m a) (ad : Admits basis pre v)
    (context : F1.FirstContext (pre ++ basis.target)) (fits : ∀ a ∈ g, Fits basis pre a .star) :
    F1.Typable m := by
  obtain ⟨e,env,wf⟩ := make_env fits
  obtain ⟨t,_,term⟩ := replay v ad env
  exact ⟨_,e,t,context,wf,term⟩

/-- Close the target body before choosing any client. Opening those variables
again, then applying the actual source substitution, recovers the complete
higher-order source. This applies to any raw supplier with an admitted trace. -/
theorem uniform (trace : Trace D [] m a) (ad : Admits basis [] trace)
    (context : F1.FirstContext basis.target)
    (valid : LocalSubstitution.Valid basis.target D (basis.sub 0)) :
    ∃ p, F1.HasType [] [] m p ∧ HasType [] [p] (.var 0) (OpenObservations.quantify D a) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [OpenObservations.quantify D a] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  obtain ⟨b,rep,typed⟩ := replay trace ad .nil
  let p := OpenObservations.quantify basis.target b
  have prod : F1.HasType [] [] m p := QuantifiedClients.close_supplier context typed
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper prod)
  have start : HasType [] [p] (.var 0) p := .var rfl kp
  have opened : HasType basis.target [p] (.var 0) b := QuantifiedClients.open_at kp start
  have restored := PointwiseSource.substitute_types opened valid
  have atSource : HasType D [p] (.var 0) a := by
    apply HasType.conv (b := a) _ rep.compare (LocalKinding.proper trace.typing)
    simpa only [List.length_nil, List.map_cons, List.map_nil, Shared.closed_omega_sub kp] using restored
  have back := OpenObservations.close_over kp atSource
  exact ⟨p,prod,back,(ApplicationDependency.of_lookup prod back).2⟩

end FrontierResearch.Lowering.SlotTrace
