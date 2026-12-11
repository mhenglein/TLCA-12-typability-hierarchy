import FrontierResearch.Lowering.ProbeCalls
import FrontierResearch.Lowering.SaturatedCalls

/-! Restore the original head when calls on its parameter take literal
lambdas. A lambda may contain further calls on that same parameter.
Direct arguments to free heads are also harmless. -/
namespace FrontierResearch.Lowering.ProbeNested
open Problem5 Problem5.Omega CriticalDemands Subject SubjectPreservation
open ArrowPrefixes ProbeRequests DomainProbe BinderMaps

/-- Follow the marked parameter under binders. Check the inside of
every argument even when the outer call itself is admissible. -/
def Calls (k : Nat) : Term → Prop
  | .var i => i ≠ k
  | .lam m => Calls (k+1) m
  | .app f u =>
    if f = .var k then (∃ m, u = .lam m) ∧ Calls k u
    else Calls k f ∧ (Calls k u ∨ (u = .var k ∧ FreeHeadLowering.freeHead (k+1) f = true))

/-- The block r is chosen now. The surrounding lists can be supplied
later by sibling calls. Only then do we choose the actual requests.
The declaration p comes last and can therefore be common to all calls. -/
private def Plan (goal : Ty → Prop) :=
  ∃ r, F1.FirstContext r ∧ ∀ {l u}, F1.FirstContext l → F1.FirstContext u →
    ∃ xs : List Ty, (∀ a ∈ xs, Request (l ++ r ++ u) [] a) ∧
      ∀ p, F1.HasKind [] p .star → (∀ a ∈ xs, Serves p a) → goal p

private theorem Plan.map (h : Plan g) (f : ∀ p, F1.HasKind [] p .star → g p → v p) : Plan v := by
  obtain ⟨r,fr,work⟩ := h
  refine ⟨r,fr,?_⟩
  intro l u fl fu
  obtain ⟨xs,all,go⟩ := work fl fu
  exact ⟨xs,all,fun p kp use => f p kp (go p kp use)⟩

private theorem Plan.both (x : Plan g) (y : Plan v) : Plan (fun p => g p ∧ v p) := by
  obtain ⟨r,fr,left⟩ := x
  obtain ⟨s,fs,right⟩ := y
  refine ⟨r ++ s,first_append fr fs,?_⟩
  intro l u fl fu
  obtain ⟨xs,ax,gx⟩ := left fl (first_append fs fu)
  obtain ⟨ys,ay,gy⟩ := right (first_append fl fr) fu
  refine ⟨xs ++ ys,?_,?_⟩
  · intro t mem
    rcases List.mem_append.mp mem with m | m
    · simpa only [List.append_assoc] using ax t m
    · simpa only [List.append_assoc] using ay t m
  · exact fun p kp use => ⟨gx p kp (fun a mem => use a (List.mem_append_left _ mem)),
      gy p kp (fun a mem => use a (List.mem_append_right _ mem))⟩

private theorem env : WellFormed d (context n) := by
  intro z hz
  exact (List.mem_replicate.mp hz).2 ▸ F1.HasKind.all (F1.HasKind.var rfl)

private theorem call (first : F1.FirstContext d) (wf : WellFormed d pre)
    (fn : F1.HasType d (context n) subject (.arr a t)) :
    Plan (fun p => F1.HasType d (pre ++ p :: context n) (.lam m) a →
      F1.HasType d (pre ++ p :: context n) (.app (.var pre.length) (.lam m)) t) := by
  obtain ⟨r,shape⟩ := ArrowPrefixes.fix
    (ProbePrefixes.result (F1.Embedding.hasType_embed fn) ProbeSharing.wf)
  have input : Pair r a a := shape.ends (pair_stable r)
  have k := F1.Boundary.typing_is_proper fn
  cases k with
  | arr ka kt =>
    have fr : F1.FirstContext r := by
      obtain ⟨_,_,cv,_⟩ := input
      exact (ProbeReflection.expose ka cv).1
    refine ⟨r,fr,?_⟩
    intro l u fl fu
    obtain ⟨b,kb,hb,retarget⟩ := ProbePadding.transport ka input fl fu
    have fresh : Pair (l ++ r ++ u) b t := hb
    have row := ProbeReflection.extract (.arr kb kt)
      (CallDichotomy.Form.arrow (law := Pair (l ++ r ++ u)) fresh .refl)
    have closed := ProbeReflection.close_request d (e := []) first
      (by simpa using row : Request (l ++ r ++ u) (d ++ []) (.arr b t))
    refine ⟨[OpenObservations.quantify d (.arr b t)],by simpa using closed,?_⟩
    intro p kp use arg
    have slot : F1.HasType d (pre ++ p :: context n) (.var pre.length) p :=
      .var (by simp) (Shared.closed_kind kp)
    have op := QuantifiedClients.specialize_prefix first (.arr kb kt) Ty.var
      (fun _ _ pos _ => .var pos) (CallCompatibleIdentity.use_at (use _ (by simp)) slot)
    rw [ConversionCore.tyIdentity] at op
    have well : WellFormed d (pre ++ p :: context n) := by
      intro z mem
      rcases List.mem_append.mp mem with old | next
      · exact wf z old
      rcases List.mem_cons.mp next with rfl | rest
      · exact Shared.closed_kind kp
      · exact env z rest
    exact .app op (retarget well arg)

private theorem body (read : BodyReads n subject d pre b t xs)
    (first : F1.FirstContext d) (wf : WellFormed d pre) (ok : Calls pre.length b) :
    Plan (fun p => F1.HasType d (pre ++ p :: context n) b t) := by
  induction read with
  | copy => exact (ok rfl).elim
  | @other i d pre t ne typed =>
    have read : BodyReads n subject d pre (.var i) t [] := .other ne typed
    exact ⟨[],trivial,fun _ _ => ⟨[],by simp,fun _ kp _ =>
      (read.result first).2.2 kp (by simp)⟩⟩
  | lam ka _ ih =>
    have under := ih first (fun a mem => by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ka
      · exact wf _ tail) ok
    exact under.map (fun _ _ inner => .lam ka inner)
  | @app d pre f a t xs v ys fn arg ihf ihv =>
    by_cases marked : f = .var pre.length
    · subst f
      rw [Calls,if_pos rfl] at ok
      obtain ⟨⟨m,rfl⟩,good⟩ := ok
      have op := call (m := m) first wf fn.operand
      exact (op.both (ihv first wf good)).map (fun _ _ pair => pair.1 pair.2)
    · rw [Calls,if_neg marked] at ok
      have left := ihf first wf ok.1
      rcases ok.2 with yes | ⟨rfl,free⟩
      · exact (left.both (ihv first wf yes)).map (fun _ _ pair => .app pair.1 pair.2)
      · apply left.map
        intro p kp before
        have kt : F1.HasKind d t .star := by
          cases F1.Boundary.typing_is_proper before with | arr _ kt => exact kt
        have k := Shared.closed_kind (d := d) kp
        exact .app (SaturatedCalls.Mixed.retype_free_head free before (.arr k kt)) (.var (by simp) k)
  | gen _ ih =>
    have under := ih ⟨inferInstance,first⟩ (fun a mem => by
      obtain ⟨t,old,rfl⟩ := List.mem_map.mp mem
      exact F1.Boundary.kind_rename (wf t old) (fun pos => pos)) (by simpa using ok)
    apply under.map
    intro p kp inner
    have stable : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename,Shared.closed_sub kp]
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom,stable] using inner
  | inst _ k ih => exact (ih first wf ok).map (fun _ _ old => .inst old k)
  | conv _ cv k ih => exact (ih first wf ok).map (fun _ _ old => .conv old cv k)

private theorem replay (read : Reads n b subject d vs t xs) (first : F1.FirstContext d)
    (enough : 1 ≤ n) (ok : Calls 0 b) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t := by
  induction read with
  | @root d _ _ marked =>
    obtain ⟨r,_,plan⟩ := body marked first (by simp [WellFormed]) ok
    obtain ⟨ys,all,play⟩ := plan (l := []) (u := []) trivial trivial
    obtain ⟨p,prod,use⟩ := (ProbeSharing.common_iff enough).mpr ⟨_,all⟩
    have arg := CriticalHead.empty_to_kinds (d := d) prod
    exact .app (.lam (F1.Boundary.typing_is_proper arg)
      (play p (F1.Boundary.typing_is_proper prod) use)) arg
  | app _ hv ih =>
    simpa [Splice.apps,List.foldl_append] using F1.HasType.app (ih first) hv
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using ih ⟨inferInstance,first⟩
  | inst _ k ih => exact .inst (ih first) k
  | conv _ cv k ih => exact .conv (ih first) cv k

theorem restore (first : F1.FirstContext d) (enough : 1 ≤ n) (ok : Calls 0 b)
    (typed : F1.HasType d (context n) (Splice.apps (inst b subject) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t := by
  obtain ⟨_,read⟩ := requests_of_reduct typed
  exact replay read first enough ok

theorem typable_iff (ok : Calls 0 b) :
    F1.Typable (Splice.apps (.app (.lam b) subject) vs) ↔
    F1.Typable (Splice.apps (inst b subject) vs) := by
  constructor
  · rintro ⟨d,g,t,first,wf,h⟩
    exact ⟨d,g,t,first,wf,typing_step h wf (CriticalHead.beta_spine (.beta _ _) vs)⟩
  · intro red
    let n := max (SingleRedex.freeWidth (Splice.apps (inst b subject) vs)) 1
    obtain ⟨t,ht⟩ := CriticalHead.common_context (n := n) red (Nat.le_max_left ..)
    exact ⟨[],_,t,trivial,env,restore (d := []) trivial (Nat.le_max_right ..) ok ht⟩

theorem not_critical (ok : Calls 0 b) :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs) := by
  intro crit
  exact crit.fails ((typable_iff ok).mpr
    (crit.smaller _ (.step (CriticalHead.beta_spine (.beta _ _) vs))))

end FrontierResearch.Lowering.ProbeNested
