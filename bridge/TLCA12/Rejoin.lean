import TLCA12.RejoinAction
import TLCA12.RejoinChoice
import TLCA12.RejoinRoute

/-!
A simultaneous schedule is necessary for universal ordinary sharing on
a finite acyclic network with unshifted suppliers. Even literal equations
on the receiving side produce counterexamples when the schedule fails.
-/
namespace TLCA12.Offset.Rejoin
open FomegaCollapse Scheme Network

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {G : Diagram V E X} {r : Nat}

/-- One normal, total labelling works simultaneously at all orders
with literal equations. It fails at every order with ordinary sharing. -/
theorem failure (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ac : Acyclic G.d) (bad : ¬ CompatibleTrails D G) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      (∀ i, Exact D i G (fun v => some (t v))) ∧
      ¬ Unbounded G.d (fun v => some (t v)) := by
  classical
  obtain ⟨a,b,s,v,e,f,dep,supply,he,hf,diff⟩ := fork fin ac bad
  let word (i : E) := watch a b (G.take i) ++ s (G.src i)
  obtain ⟨F,p,order⟩ := Fork.split (u := word e) (v := word f) diff
  obtain ⟨es,_,all⟩ := ports
  let ws := es.map word
  have known (i : E) : Fork.Known ws (word i) :=
    ⟨word i,List.mem_map_of_mem (all i),⟨[],rfl⟩⟩
  obtain ⟨n,limit⟩ := F.ceiling ws
  let K := F.ctx ws
  let A (u : V) := F.code ws n (s u)
  let B (i : E) := F.code ws n (word i)
  have conflict (j k : E) (hj : word j = p ++ F.left) (hk : word k = p ++ F.right) :
      B j = .arr (B k) (Fan.name K) := by
    have size := limit _ (known k)
    rw [hk] at size
    unfold B
    rw [hj,hk,F.force p size]
  have path : Routing D G v (wrap (2*n+1) (Fan.name K)) A B := by
    refine ⟨fun _ => Fork.code_fits _,fun _ => Fork.code_fits _,?_,?_,?_⟩
    · exact fun i => ⟨F.action ws dep i,fun j => Fork.peel dep limit _ (known j)⟩
    · intro u
      rcases supply u with hz | ⟨i,hi,eq⟩
      · exact .inl (by unfold A; rw [hz,F.zero])
      · exact .inr ⟨i,hi,congrArg (F.code ws n) eq⟩
    · rcases order with ⟨l,g⟩ | ⟨l,g⟩
      · exact ⟨e,he,f,hf,conflict e f l g⟩
      · exact ⟨f,hf,e,he,conflict f e l g⟩
  obtain ⟨t,nn,feed,sol⟩ := path.compile ac _ (normal n) (badSub n) (typingIn n K 0)
  refine ⟨t,nn,sol,fun h => ?_⟩
  obtain ⟨i,atI⟩ := (finiteOrder fin).mp h
  obtain ⟨_,_,g⟩ := feed.cut fin ac atI
  exact forbidden n g

/-- The same result holds between literal equations and variable use.
The negative implication tests only total normal programs at a single
source order, allowing an arbitrary target order. -/
theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ac : Acyclic G.d) (zero : Direct G)
    (R : (V → Option Tm) → Prop)
    (lo : ∀ p, Exact D r G p → R p)
    (hi : ∀ p, R p → At D r G p) :
    (∀ p, R p ↔ AtOrder r G.d p) ↔ CompatibleTrails D G := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,_,ok,no⟩ := failure fin ports ac bad
    exact no ((h _).mp (lo _ (ok r))).omega
  · intro h p
    exact ⟨fun g => (trailEquivalence fin ac zero h r p).mp (hi p g),
      fun g => lo p (Exact.ordinary D g)⟩

theorem same (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    (zero : Direct G) (r : Nat) :
    (∀ p, At D r G p ↔ AtOrder r G.d p) ↔ Schedulable D G :=
  (criterion fin ports ac zero (At D r G) (fun _ => Exact.test zero) (fun _ h => h)).trans
    (schedule_iff fin ac zero).symm

theorem normalTest (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ac : Acyclic G.d) (zero : Direct G) (r : Nat) :
    (∀ t : V → Tm, (∀ v, (t v).Normal) →
      Exact D r G (fun v => some (t v)) → Unbounded G.d (fun v => some (t v))) ↔
      CompatibleTrails D G := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,nm,ok,no⟩ := failure fin ports ac bad
    exact no (h t nm (ok r))
  · intro h t _ ok
    exact ((trailEquivalence fin ac zero h r _).mp (ok.test zero)).omega

/-- At any positive target order, allowing receiving words at the source
and requiring ordinary sharing at the target has two independent tests.
Use the weakest source test for sufficiency and the strongest for necessity. -/
theorem necessary (fin : FiniteGraph V) (ports : FiniteGraph E)
    (lower : ∀ t : V → Tm, (∀ v, (t v).Normal) →
      (∃ i, Exact D i G (fun v => some (t v))) →
      AtOrder r G.d (fun v => some (t v))) :
    Acyclic G.d ∧ CompatibleTrails D G := by
  have ac : Acyclic G.d := by
    apply Classical.byContradiction
    intro cyc
    obtain ⟨t,nm,h⟩ := Network.hierarchy cyc r
    have ok := (h (r+1)).mpr (Nat.lt_succ_self _)
    exact Nat.lt_irrefl _ ((h r).mp (lower t nm ⟨_,Exact.ordinary D ok⟩))
  refine ⟨ac,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,nm,ok,no⟩ := failure fin ports ac bad
  exact no (lower t nm ⟨0,ok 0⟩).omega

theorem descent (fin : FiniteGraph V) (ports : FiniteGraph E)
    (zero : Direct G) (hr : 1 ≤ r) (R : Requirement V)
    (lo : ∀ i p, Exact D i G p → R i p)
    (hi : ∀ i p, R i p → At D i G p) :
    (∀ p, (∃ i, R i p) → AtOrder r G.d p) ↔
      Acyclic G.d ∧ CompatibleTrails D G := by
  constructor
  · intro lower
    apply necessary (r := r) fin ports
    rintro t _ ⟨i,ok⟩
    exact lower _ ⟨i,lo i _ ok⟩
  · rintro ⟨ac,paths⟩ p ⟨i,ok⟩
    have sol := (trailEquivalence fin ac zero paths i p).mp (hi i p ok)
    exact (Network.classification fin hr).mpr ac p sol.omega

theorem normalDescent (fin : FiniteGraph V) (ports : FiniteGraph E)
    (zero : Direct G) (hr : 1 ≤ r) :
    (∀ t : V → Tm, (∀ v, (t v).Normal) →
      (∃ i, Exact D i G (fun v => some (t v))) →
      AtOrder r G.d (fun v => some (t v))) ↔
      Acyclic G.d ∧ CompatibleTrails D G := by
  refine ⟨necessary fin ports,fun good _ _ h => ?_⟩
  exact (descent fin ports zero hr (fun i p => Exact D i G p) (fun _ _ h => h)
    (fun _ _ h => h.test zero)).mpr good _ h

end TLCA12.Offset.Rejoin
