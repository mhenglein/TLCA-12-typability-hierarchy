import TLCA12.OffsetTrail
import TLCA12.OffsetFan

/-!
At a conflicting vertex, apply the first selected input to the second.
The predecessors relay the same closed program g. Substitution along a
topological order forces an ordinary typing of g g. Vertices outside
the predecessor set can simply return the identity.
-/
namespace TLCA12.Offset.Rejoin
open Network Scheme FomegaCollapse

variable {V E X : Type} {G : Diagram V E X} {K : List Kind}
  {D : Alphabet X} {p : V → Option Tm} {r : Nat}

/-- Ask for literal type equality on every port after applying its
receiving word. There is no action on the supplier side. -/
def Exact (D : Alphabet X) (r : Nat) (G : Diagram V E X) (p : V → Option Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (A : V → Con K .star) (B : E → Con K .star),
    (∀ v, (A v).Fits r) ∧ (∀ e, (B e).Fits r) ∧
    (∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v)) ∧
    ∀ e, S.run (G.take e) (B e) = A (G.src e)

theorem Exact.test (z : Direct G) (h : Exact D r G p) : At D r G p := by
  obtain ⟨K,S,A,B,out,inp,judg,eq⟩ := h
  refine ⟨K,S,A,B,out,inp,judg,fun e => ?_⟩
  rw [z e,eq e]
  exact .var rfl (out _)

theorem Exact.ordinary (D : Alphabet X) (h : AtOrder r G.d p) : Exact D r G p := by
  obtain ⟨K,T,sol⟩ := h
  refine ⟨K,.idle ..,T,fun e => T (G.src e),fun v => (sol v).1,
    fun _ => (sol _).1,?_,fun _ => Action.idle_run ..⟩
  intro v t e
  simpa only [Diagram.d,List.map_map,Function.comp_def] using (sol v).2 t e

private theorem inductionPlan {d : V → List V} (fin : FiniteGraph V) (ac : Acyclic d)
    (P : V → Prop) (step : ∀ v, (∀ u ∈ d v, P u) → P v) : ∀ v, P v := by
  have go (past todo) (s : Plan d past todo) (old : ∀ v ∈ past, P v) :
      ∀ v ∈ todo, P v := by
    induction todo generalizing past with
    | nil => simp
    | cons v vs ih =>
      have next := step v (fun u h => old _ (s.2.1 u h))
      exact List.forall_mem_cons.mpr ⟨next,ih _ s.2.2 (List.forall_mem_cons.mpr ⟨next,old⟩)⟩
  obtain ⟨xs,s,all⟩ := schedule fin ac
  exact fun v => go [] xs s (by simp) v (all v)

def Feeds (d : V → List V) (v : V) (g : Tm) (t : V → Tm) :=
  (∀ u, Before d u v → (t u).sub (fun _ => g) = g) ∧
    (t v).sub (fun _ => g) = .ap g g

theorem Feeds.cut {d : V → List V} {v : V} {g : Tm} {t : V → Tm}
    (fin : FiniteGraph V) (ac : Acyclic d) (feed : Feeds d v g t)
    (h : AtOrder r d (fun u => some (t u))) :
    ∃ (W : List Kind) (A : Con W .star), Ranked r [] (.ap g g) A := by
  obtain ⟨W,T,sol⟩ := h
  have close (w : V) (old : ∀ u ∈ d w, Ranked r [] g (T u)) :
      Ranked r [] ((t w).sub fun _ => g) (T w) := by
    apply ((sol w).2 _ rfl).cut
    intro i A e _
    rw [List.getElem?_map] at e
    obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact old u (List.mem_of_getElem? h)
  have pred : ∀ u, Before d u v → Ranked r [] g (T u) := by
    apply inductionPlan fin ac
    intro u ih e
    have hu := close u (fun w hw => ih w hw (Before.trans ⟨0,.snoc .nil hw⟩ e))
    rwa [feed.1 u e] at hu
  have endTerm := close v (fun u h => pred _ ⟨0,.snoc .nil h⟩)
  rw [feed.2] at endTerm
  exact ⟨W,_,endTerm⟩

/-- A path assignment with one arrow mismatch. A vertex with an
empty path can be supplied with the common inhabitant of H. -/
structure Routing (D : Alphabet X) (G : Diagram V E X) (v : V)
    (H : Con K .star) (A : V → Con K .star) (B : E → Con K .star) : Prop where
  out : ∀ u, (A u).Fits 0
  inp : ∀ e, (B e).Fits 0
  tests : ∀ i, ∃ S : Action D i K, ∀ e, S.run (G.take e) (B e) = A (G.src e)
  supply : ∀ u, A u = H ∨ ∃ e ∈ G.slots u, A u = B e
  conflict : ∃ e ∈ G.slots v, ∃ f ∈ G.slots v, B e = .arr (B f) (Fan.name K)

variable {v : V} {H : Con K .star} {A : V → Con K .star} {B : E → Con K .star}

private theorem incoming {u : V} {e : E} (h : e ∈ G.slots u) :
    Before G.d (G.src e) u :=
  ⟨0,.snoc .nil (List.mem_map_of_mem h)⟩

theorem Routing.compile (ac : Acyclic G.d) (path : Routing D G v H A B) (g : Tm)
    (nm : g.Normal) (cl : ∀ σ, g.sub σ = g) (ty : ∀ Γ, Ranked 0 Γ g H) :
    ∃ t : V → Tm, (∀ u, (t u).Normal) ∧ Feeds G.d v g t ∧
      ∀ i, Exact D i G (fun u => some (t u)) := by
  classical
  let T (u : V) := if Before G.d u v then A u else Fan.name K
  let U (e : E) := if Before G.d (G.src e) v then B e else Fan.name K
  have out (u) : (T u).Fits 0 := by
    unfold T
    split
    · exact path.out _
    · exact Fan.good _ _
  have inp (e) : (U e).Fits 0 := by
    unfold U
    split
    · exact path.inp _
    · exact Fan.good _ _
  have get (u) (e) (he : e ∈ G.slots u) :
      ((G.slots u).map U)[(G.slots u).idxOf e]? = some (U e) := by
    have h := List.idxOf_lt_length_iff.mpr he
    simp [h,List.getElem_idxOf h]
  have offer (u) : ∃ t : Tm, t.Normal ∧ Ranked 0 ((G.slots u).map U) t (T u) ∧
      (Before G.d u v → t.sub (fun _ => g) = g) ∧
      (u = v → t.sub (fun _ => g) = .ap g g) := by
    by_cases e : u = v
    · subst u
      obtain ⟨a,ha,b,hb,eq⟩ := path.conflict
      have use : U a = .arr (U b) (T v) := by
        simp only [U,T,ite_eq_left (incoming ha),ite_eq_left (incoming hb),ite_eq_right (ac v),eq]
      refine ⟨.ap (.var ((G.slots v).idxOf a)) (.var ((G.slots v).idxOf b)),
        by simp [Tm.Normal],.ap (a := U b) ?_ (.var (get _ _ hb) (inp b)),
        fun h => (ac v h).elim,fun _ => rfl⟩
      rw [← use]
      exact .var (get _ _ ha) (inp a)
    by_cases h : Before G.d u v
    · have eq : T u = A u := ite_eq_left h
      rcases path.supply u with empty | ⟨a,ha,ea⟩
      · exact ⟨g,nm,by rw [eq,empty]; exact ty _,fun _ => cl _,fun bad => (e bad).elim⟩
      · have prev := (incoming ha).trans h
        have same : T u = U a := eq.trans (ea.trans (ite_eq_left prev).symm)
        refine ⟨.var ((G.slots u).idxOf a),trivial,?_,fun _ => rfl,fun bad => (e bad).elim⟩
        rw [same]
        exact .var (get _ _ ha) (inp a)
    · refine ⟨.lam (.var 0),trivial,?_,fun bad => (h bad).elim,fun bad => (e bad).elim⟩
      rw [show T u = Fan.name K from ite_eq_right h]
      exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  obtain ⟨t,info⟩ := Classical.axiomOfChoice offer
  refine ⟨t,fun u => (info u).1,⟨fun u => (info u).2.2.1,(info v).2.2.2 rfl⟩,?_⟩
  intro i
  obtain ⟨S,next⟩ := path.tests i
  refine ⟨K,S,T,U,fun u => (out u).mono (Nat.zero_le _),fun e => (inp e).mono (Nat.zero_le _),
    fun u m e => ?_,fun e => ?_⟩
  · cases e
    exact (info u).2.1.mono (Nat.zero_le _)
  · unfold T U
    split
    · exact next e
    · rw [← S.seq_eq]; rfl

end TLCA12.Offset.Rejoin
