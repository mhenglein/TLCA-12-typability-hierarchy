import TLCA12.DualDelay
import TLCA12.Rejoin

/-! Compile conflicts even when substitutions operate on both
sides. Enforcement of unused ports is separate from the cut argument. -/
namespace TLCA12.Offset.Dual
open Network Scheme FomegaCollapse Rejoin

variable {V E X : Type} {G : Diagram V E X} {K : List Kind}
  {D : Alphabet X} {p : V → Option Tm} {r n : Nat} {a b : X}

/-- Check every port by literal equality, including unmentioned ports. -/
def Literal (D : Alphabet X) (r : Nat) (G : Diagram V E X) (p : V → Option Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (A : V → Con K .star) (B : E → Con K .star),
    (∀ v, (A v).Fits r) ∧ (∀ e, (B e).Fits r) ∧
    (∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v)) ∧
    ∀ e, S.run (G.take e) (B e) = S.run (G.give e) (A (G.src e))

theorem Literal.test (h : Literal D r G p) : At D r G p := by
  obtain ⟨K,S,A,B,out,inp,term,eq⟩ := h
  refine ⟨K,S,A,B,out,inp,term,fun e => ?_⟩
  rw [eq e]
  exact .var rfl (S.fit _ (out _))

theorem Literal.ordinary (D : Alphabet X) (h : AtOrder r G.d p) : Literal D r G p := by
  obtain ⟨K,T,sol⟩ := h
  refine ⟨K,.idle ..,T,fun e => T (G.src e),fun v => (sol v).1,
    fun _ => (sol _).1,?_,fun _ => by simp⟩
  intro v t e
  simpa only [Diagram.d,List.map_map,Function.comp_def] using (sol v).2 t e

def Failure (D : Alphabet X) (G : Diagram V E X) :=
  ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
    (∀ i, Literal D i G (fun v => some (t v))) ∧
    ¬ Unbounded G.d (fun v => some (t v))

def seed (n : Nat) (K : List Kind) := wrap (2*n+1) (Fan.name K)

/-- At every vertex we can start at the same closed type or relay a port.
At the conflict we can instead apply one port to the seed or another port. -/
structure Route (G : Diagram V E X) (v : V) (n : Nat) (keep : E → Prop)
    (A : V → Con K .star) (B : E → Con K .star) : Prop where
  out : ∀ u, (A u).Fits 0
  inp : ∀ e, (B e).Fits 0
  offer : ∀ u, A u = seed n K ∨ ∃ e ∈ G.slots u, keep e ∧ A u = B e
  clash : ∃ e ∈ G.slots v, keep e ∧
    (B e = .arr (seed n K) (Fan.name K) ∨
      ∃ f ∈ G.slots v, keep f ∧ B e = .arr (B f) (Fan.name K))

private theorem wrapRen {L : List Kind} (ρ : KRen K L) (n : Nat) :
    (wrap n (Fan.name K)).ren ρ = wrap n (Fan.name L) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrap,Con.ren,ih]; rfl

variable {v : V} {A : V → Con K .star} {B : E → Con K .star} {keep : E → Prop}

theorem Route.complete [DecidableEq X] (ports : FiniteGraph E)
    (path : Route G v n keep A B) (S : Table D a b K)
    (tests : ∀ e, keep e → S.act.run (G.take e) (B e) = S.act.run (G.give e) (A (G.src e))) :
    ∃ (L : List Kind) (T : Table D a b L) (C : V → Con L .star) (U : E → Con L .star),
      Route G v n (fun _ => True) C U ∧
      ∀ e, T.act.run (G.take e) (U e) = T.act.run (G.give e) (C (G.src e)) := by
  classical
  obtain ⟨es,_,all⟩ := ports
  obtain ⟨L,T,ρ,emb,fill⟩ := S.cover es G.take
    (fun e => S.act.run (G.give e) (A (G.src e))) (fun _ => S.act.fit _ (path.out _))
  let C := fun u => (A u).ren ρ
  have choose (e) : ∃ Z : Con L .star, Z.Fits 0 ∧ (keep e → Z = (B e).ren ρ) ∧
      T.act.run (G.take e) Z = T.act.run (G.give e) (C (G.src e)) := by
    unfold C
    rw [emb]
    by_cases k : keep e
    · exact ⟨_,(path.inp e).ren ρ,fun _ => rfl,by rw [emb,tests e k]⟩
    obtain ⟨Z,g,h⟩ := fill e (all e)
    exact ⟨Z,g,fun s => False.elim (k s),h⟩
  obtain ⟨U,info⟩ := Classical.axiomOfChoice choose
  have same := fun e => (info e).2.1
  refine ⟨L,T,C,U,⟨fun u => (path.out u).ren _,fun e => (info e).1,?_,?_⟩,
    fun e => (info e).2.2⟩
  · intro u
    rcases path.offer u with h|⟨e,he,k,eq⟩
    · left
      unfold C
      rw [h,seed,wrapRen]
      rfl
    · exact .inr ⟨e,he,trivial,by unfold C; rw [same e k,eq]⟩
  · obtain ⟨e,he,k,h⟩ := path.clash
    refine ⟨e,he,trivial,?_⟩
    rw [same e k]
    rcases h with eq|⟨f,hf,kf,eq⟩
    · left
      rw [eq,Con.ren,seed,wrapRen]
      rfl
    · exact .inr ⟨f,hf,trivial,by rw [same f kf,eq]; rfl⟩

private theorem incoming {u : V} {e : E} (h : e ∈ G.slots u) :
    Before G.d (G.src e) u :=
  ⟨0,.snoc .nil (List.mem_map_of_mem h)⟩

/-- Keep exactly the producers that can reach v. The client uses
either two ports or one port and a fresh closed copy of the same seed. -/
theorem Route.compile (fin : FiniteGraph V) (ac : Acyclic G.d)
    (path : Route G v n (fun _ => True) A B) (S : Table D a b K)
    (tests : ∀ e, S.act.run (G.take e) (B e) = S.act.run (G.give e) (A (G.src e))) :
    Failure D G := by
  classical
  let g := badTerm n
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
      obtain ⟨i,hi,_,clash⟩ := path.clash
      have arg : ∃ C t, U i = .arr C (T v) ∧ t.Normal ∧
          Ranked 0 ((G.slots v).map U) t C ∧ t.sub (fun _ => g) = g := by
        rcases clash with eq|⟨j,hj,_,eq⟩
        · refine ⟨seed n K,g,?_,normal n,typingIn n K 0 _,badSub n _⟩
          simp only [U,T,ite_eq_left (incoming hi),ite_eq_right (ac v),eq]
        · refine ⟨U j,.var ((G.slots v).idxOf j),?_,trivial,
            .var (get _ _ hj) (inp j),rfl⟩
          simp only [U,T,ite_eq_left (incoming hi),ite_eq_left (incoming hj),
            ite_eq_right (ac v),eq]
      obtain ⟨C,t,eq,nm,typed,sub⟩ := arg
      refine ⟨.ap (.var ((G.slots v).idxOf i)) t,
        by simp [Tm.Normal,nm],.ap (a := C) ?_ typed,fun h => (ac v h).elim,
        fun _ => by simp only [Tm.sub,sub]⟩
      rw [← eq]
      exact .var (get _ _ hi) (inp i)
    by_cases h : Before G.d u v
    · have eq : T u = A u := ite_eq_left h
      rcases path.offer u with empty|⟨i,hi,_,ei⟩
      · exact ⟨g,normal n,by rw [eq,empty]; exact typingIn n K 0 _,
          fun _ => badSub n _,fun bad => (e bad).elim⟩
      · have prev := (incoming hi).trans h
        have same : T u = U i := eq.trans (ei.trans (ite_eq_left prev).symm)
        refine ⟨.var ((G.slots u).idxOf i),trivial,?_,fun _ => rfl,fun bad => (e bad).elim⟩
        rw [same]
        exact .var (get _ _ hi) (inp i)
    · refine ⟨.lam (.var 0),trivial,?_,fun bad => (h bad).elim,fun bad => (e bad).elim⟩
      rw [show T u = Fan.name K from ite_eq_right h]
      exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  obtain ⟨t,info⟩ := Classical.axiomOfChoice offer
  refine ⟨t,fun u => (info u).1,?_,?_⟩
  · intro i
    refine ⟨K,S.raise i,T,U,fun u => (out u).mono (Nat.zero_le _),
      fun e => (inp e).mono (Nat.zero_le _),fun u m e => ?_,fun e => ?_⟩
    · cases e
      exact (info u).2.1.mono (Nat.zero_le _)
    · rw [S.run_raise,S.run_raise]
      unfold U T
      split
      · exact tests e
      · rw [← S.act.seq_eq,← S.act.seq_eq]; rfl
  · intro h
    have feeds : Feeds G.d v g t := ⟨fun u => (info u).2.2.1,(info v).2.2.2 rfl⟩
    obtain ⟨_,hi⟩ := (finiteOrder fin).mp h
    obtain ⟨_,_,ht⟩ := feeds.cut fin ac hi
    exact forbidden n ht

theorem Route.failure [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ac : Acyclic G.d) (path : Route G v n keep A B) (S : Table D a b K)
    (tests : ∀ e, keep e → S.act.run (G.take e) (B e) = S.act.run (G.give e) (A (G.src e))) :
    Failure D G := by
  obtain ⟨_,T,_,_,p,t⟩ := path.complete ports S tests
  exact p.compile fin ac T t

end TLCA12.Offset.Dual
