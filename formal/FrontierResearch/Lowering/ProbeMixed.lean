import FrontierResearch.Lowering.ProbeCalls
import FrontierResearch.Lowering.SaturatedCalls

/-! Keep exactly the requests outside the calls whose arguments can be
retargeted. A bare variable supplied to a free head also imposes no
request. Only the operator request disappears at a flexible call. -/
namespace FrontierResearch.Lowering.ProbeMixed
open Problem5 Problem5.Omega CriticalDemands Subject SubjectPreservation
open ArrowPrefixes ProbeRequests DomainProbe BinderMaps FixedOperator

/-- Split the list of actual uses at the syntactic occurrence count.
In particular, a test on an argument never hides uses inside it. -/
def kept (accept : Term → Bool) (k : Nat) : Term → List Ty → List Ty
  | .var _, xs => xs
  | .lam b, xs => kept accept (k+1) b xs
  | .app f v, xs =>
    let left := kept accept k f (xs.take (occurrences k f))
    let right := kept accept k v (xs.drop (occurrences k f))
    if f = .var k ∧ accept v = true then right
    else if v = .var k ∧ FreeHeadLowering.freeHead (k+1) f = true then left
    else left ++ right

theorem subset {b : Term} {xs : List Ty} (mem : t ∈ kept accept k b xs) : t ∈ xs := by
  induction b generalizing k xs t with
  | var => exact mem
  | lam _ ih => exact ih mem
  | app f v left right =>
    have l : ∀ a ∈ kept accept k f (xs.take (occurrences k f)), a ∈ xs := by
      intro a m
      exact List.mem_of_mem_take (left m)
    have r : ∀ a ∈ kept accept k v (xs.drop (occurrences k f)), a ∈ xs := by
      intro a m
      exact List.mem_of_mem_drop (right m)
    simp only [kept] at mem
    split at mem
    · exact r _ mem
    split at mem
    · exact l _ mem
    exact (List.mem_append.mp mem).elim (l _) (r _)

/-- The new argument type may depend on the old input but must be
available before choosing the shared declaration for the client. -/
def Flexible (accept : Term → Bool) (r : List Kind) :=
  ∀ {v d a s}, accept v = true → F1.HasKind d a .star → Pair s a a →
    ∃ b, F1.HasKind d b .star ∧ Pair r b b ∧
      ∀ {g}, WellFormed d g → F1.HasType d g v a → F1.HasType d g v b

private def Plan (r : List Kind) (goal : Ty → Prop) :=
  ∃ xs : List Ty, (∀ a ∈ xs, Request r [] a) ∧
    ∀ p, F1.HasKind [] p .star → (∀ a ∈ xs, Serves p a) → goal p

private theorem Plan.map (h : Plan r g) (f : ∀ p, F1.HasKind [] p .star → g p → v p) :
    Plan r v := by
  obtain ⟨xs,all,go⟩ := h
  exact ⟨xs,all,fun p kp use => f p kp (go p kp use)⟩

private theorem Plan.both (x : Plan r g) (y : Plan r v) : Plan r (fun p => g p ∧ v p) := by
  obtain ⟨xs,ax,gx⟩ := x
  obtain ⟨ys,ay,gy⟩ := y
  refine ⟨xs ++ ys,fun a m => (List.mem_append.mp m).elim (ax a) (ay a),?_⟩
  exact fun p kp use => ⟨gx p kp (fun a mem => use a (List.mem_append_left _ mem)),
    gy p kp (fun a mem => use a (List.mem_append_right _ mem))⟩

private theorem env : WellFormed d (context n) := by
  intro z hz
  exact (List.mem_replicate.mp hz).2 ▸ F1.HasKind.all (F1.HasKind.var rfl)

private theorem call (flex : Flexible accept r) (hit : accept v = true)
    (first : F1.FirstContext d) (wf : WellFormed d pre)
    (fn : F1.HasType d (context n) subject (.arr a t)) :
    Plan r (fun p => F1.HasType d (pre ++ p :: context n) v a →
      F1.HasType d (pre ++ p :: context n) (.app (.var pre.length) v) t) := by
  obtain ⟨s,shape⟩ := ArrowPrefixes.fix
    (ProbePrefixes.result (F1.Embedding.hasType_embed fn) ProbeSharing.wf)
  have input : Pair s a a := shape.ends (pair_stable s)
  have k := F1.Boundary.typing_is_proper fn
  cases k with
  | arr ka kt =>
    obtain ⟨b,kb,hb,retarget⟩ := flex hit ka input
    have fresh : Pair r b t := hb
    have row := ProbeReflection.extract (.arr kb kt)
      (CallDichotomy.Form.arrow (law := Pair r) fresh .refl)
    have closed := ProbeReflection.close_request d (e := []) first
      (by simpa using row : Request r (d ++ []) (.arr b t))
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

private theorem body (flex : Flexible accept r) (read : BodyReads n subject d pre b t xs)
    (first : F1.FirstContext d) (wf : WellFormed d pre)
    (ok : ∀ a ∈ kept accept pre.length b xs, Request r [] a) :
    Plan r (fun p => F1.HasType d (pre ++ p :: context n) b t) := by
  induction read with
  | copy typed =>
    have here := BodyReads.copy (u := subject) typed
    exact ⟨_,ok,fun _ kp use => (here.result first).2.2 kp use⟩
  | @other i d pre t ne typed =>
    have read : BodyReads n subject d pre (.var i) t [] := .other ne typed
    exact ⟨[],by simp,fun _ kp _ => (read.result first).2.2 kp (by simp)⟩
  | lam ka _ ih =>
    have under := ih first (fun a mem => by
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ka
      · exact wf _ tail) ok
    exact under.map (fun _ _ inner => .lam ka inner)
  | @app d pre f a t xs v ys fn arg ihf ihv =>
    have len := (fn.result first).1
    simp only [kept,← len,List.take_left,List.drop_left] at ok
    split at ok
    · rename_i marked
      obtain ⟨rfl,hit⟩ := marked
      exact ((call flex hit first wf fn.operand).both (ihv first wf ok)).map
        (fun _ _ pair => pair.1 pair.2)
    split at ok
    · rename_i direct
      obtain ⟨rfl,free⟩ := direct
      apply (ihf first wf ok).map
      intro p kp before
      have kt : F1.HasKind d t .star := by
        cases F1.Boundary.typing_is_proper before with | arr _ kt => exact kt
      have k := Shared.closed_kind (d := d) kp
      exact .app (SaturatedCalls.Mixed.retype_free_head free before (.arr k kt)) (.var (by simp) k)
    · have l := ihf first wf (fun a m => ok a (List.mem_append_left _ m))
      have v := ihv first wf (fun a m => ok a (List.mem_append_right _ m))
      exact (l.both v).map (fun _ _ pair => .app pair.1 pair.2)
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


/-- Retain just the old uses in `kept`. Every discarded operator may
change its input, but the actual argument and result must survive. -/
theorem restore (first : F1.FirstContext d) (enough : 1 ≤ n)
    (read : Reads n b subject d vs t xs) (flex : Flexible accept r)
    (ok : ∀ a ∈ kept accept 0 b xs, Request r [] a) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t := by
  induction read with
  | @root d _ _ marked =>
    obtain ⟨ys,all,play⟩ := body flex marked first (by simp [WellFormed]) ok
    obtain ⟨p,prod,use⟩ := (ProbeSharing.common_iff enough).mpr ⟨r,all⟩
    have arg := CriticalHead.empty_to_kinds (d := d) prod
    exact .app (.lam (F1.Boundary.typing_is_proper arg)
      (play p (F1.Boundary.typing_is_proper prod) use)) arg
  | app _ hv ih =>
    simpa [Splice.apps,List.foldl_append] using F1.HasType.app (ih first ok) hv
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using ih ⟨inferInstance,first⟩ ok
  | inst _ k ih => exact .inst (ih first ok) k
  | conv _ cv k ih => exact .conv (ih first ok) cv k

theorem first (req : Request r e t) : F1.FirstContext r := by
  induction req with
  | arrow fr => exact fr
  | all _ ih | conv _ _ ih => exact ih

/-- If a single use remains, its actual prefix must defeat flexibility
in every marked typing of a critical reduct. -/
theorem critical_one (bad : CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs))
    (fd : F1.FirstContext d) (enough : 1 ≤ n) (read : Reads n b subject d vs t xs)
    (one : kept accept 0 b xs = [a]) :
    ∃ r, Request r [] a ∧ ¬ Flexible accept r := by
  have m : a ∈ xs := subset (k := 0) (accept := accept) (b := b) (by simp [one])
  obtain ⟨r,h⟩ := (ProbeSharing.classify enough).mp ((read.result fd).2.1 _ m)
  refine ⟨r,h,?_⟩
  intro flex
  have wf : WellFormed d (context n) := fun _ m =>
    (List.mem_replicate.mp m).2 ▸ F1.HasKind.all (.var rfl)
  apply bad.fails
  exact ⟨d,_,t,fd,wf,restore fd enough read flex (by simpa [one] using h)⟩

/-- A closed lambda that can begin with no inner binders can always
be moved to the bare use's list, whatever the latter turns out to be. -/
def StartsEmpty (accept : Term → Bool) :=
  ∀ v, accept v = true → (∃ m, v = .lam m) ∧ ProbePadding.Fits [] [] [] v

theorem any_prefix (base : StartsEmpty accept) (fr : F1.FirstContext r) : Flexible accept r := by
  intro v d a s hit _ _
  obtain ⟨⟨m,rfl⟩,fit⟩ := base v hit
  obtain ⟨u,arg,pair⟩ := ProbePadding.pad (l := []) (by simp [WellFormed]) fit trivial fr
  have here : F1.HasType d [] (.lam m) u := CriticalHead.empty_to_kinds (n := 0) arg
  refine ⟨u,F1.Boundary.typing_is_proper here,pair,?_⟩
  intro g _ _
  have extended := typing_rename here id (g' := g) (by simp)
  simpa only [rename_id] using extended

/-- No restriction on how the remaining occurrence is used. Its type
is read from the reduct itself and preserved in the reconstruction. -/
theorem one_bare (fd : F1.FirstContext d) (enough : 1 ≤ n)
    (read : Reads n b subject d vs t xs) (base : StartsEmpty accept)
    (one : kept accept 0 b xs = [a]) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t := by
  have m : a ∈ xs := subset (k := 0) (accept := accept) (b := b) (by simp [one])
  obtain ⟨r,h⟩ := (ProbeSharing.classify enough).mp ((read.result fd).2.1 _ m)
  exact restore fd enough read (any_prefix base (first h)) (by simpa [one] using h)

end FrontierResearch.Lowering.ProbeMixed
