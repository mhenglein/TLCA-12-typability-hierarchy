import TLCA12.CyclicSync
import TLCA12.CyclicRoute

/-! Reuse both kinds of suffix table. For a taking word alone,
its preimage of the seed goes in the second input coordinate. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual Rejoin FomegaCollapse

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}
  {a b : X} {s : V → List X} {v : V} {t : V → Nat} {e f : E} {es : List E}

def requests (a b : X) (G : Diagram V E X) (s : V → List X) (es : List E) :=
  words a b G s es ++ es.map (fun i => watch a b (G.take i))

private theorem old {w : List X} (h : Fork.Known (words a b G s es) w) :
    Fork.Known (requests a b G s es) w := by
  obtain ⟨p,hp,q⟩ := h
  exact ⟨p,List.mem_append_left _ hp,q⟩

private theorem taking (all : ∀ i, i ∈ es) (i : E) :
    Fork.Known (requests a b G s es) (watch a b (G.take i) ++ []) := by
  rw [List.append_nil]
  exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (all i)),⟨[],rfl⟩⟩

/-- The faulty port need not be a predecessor of any chosen signal. -/
theorem mismatch (fin : FiniteGraph V) (ports : FiniteGraph E)
    (dep : D.dep a b) (ground : ∀ u, Grounded a b G s t u)
    (he : e ∈ G.slots v) (bad : ¬ Matches a b G s e) : Counter D G := by
  classical
  obtain ⟨es,_,all⟩ := id ports
  let ws := requests a b G s es
  let code := Single.code ws
  let K := Single.ctx ws
  let A (u : V) := code (s u)
  let B (i : E) := if Matches a b G s i then code (Dual.block a b G s i) else Single.wrong K
  let C (i : E) := code (watch a b (G.take i))
  let S := Single.table ws dep
  have wire : Wiring G v 0 t A B C := by
    refine ⟨fun _ => Single.fits _ _,?_,fun _ => Single.fits _ _,?_,
      ⟨e,he,.inl (ite_eq_right bad)⟩⟩
    · intro i
      unfold B
      split
      · exact Single.fits _ _
      · exact ⟨⟨Fan.good _ _,Fan.good _ _⟩,Fan.good _ _⟩
    · intro u
      rcases ground u with zero|⟨i,hi,start|⟨lt,good,p⟩⟩
      · exact .inl (by unfold A code; rw [zero,Single.empty])
      · exact .inr ⟨i,hi,.inl (congrArg code start)⟩
      · exact .inr ⟨i,hi,.inr ⟨lt,by unfold A B; rw [ite_eq_left good,p]⟩⟩
  apply wire.compile fin ports S
  · intro i _
    by_cases m : Matches a b G s i
    · unfold B
      rw [ite_eq_left m]
      exact Dual.balance all S code (Single.empty ws)
        (fun u _ h => Single.peel dep u (old h)) i m
    · have known : Fork.Known ws (s (G.src i)) := old (listed all i).2
      unfold B A code S
      rw [ite_eq_right m,Single.mismatch dep _ known m,← Action.seq_eq]
      rfl
  · intro i
    have h : Fork.Known ws (watch a b (G.take i) ++ []) := taking all i
    have p := Single.peel dep (G.take i) h
    rw [List.append_nil,Single.empty] at p
    exact p

/-- All occurring ports match. An incompatible pair can still
force an ordinary solution to type a closed self-application. -/
theorem split (fin : FiniteGraph V) (ports : FiniteGraph E)
    (dep : D.dep a b) (ground : ∀ u, Grounded a b G s t u)
    (ok : ∀ i, Used G i → Matches a b G s i)
    (he : e ∈ G.slots v) (hf : f ∈ G.slots v)
    (diff : ¬ Comparable (Dual.block a b G s e) (Dual.block a b G s f)) : Counter D G := by
  obtain ⟨F,p,order⟩ := Fork.split diff
  obtain ⟨es,_,all⟩ := id ports
  let ws := requests a b G s es
  obtain ⟨n,limit⟩ := F.ceiling ws
  let K := F.ctx ws
  let code := F.code ws n
  let A (u : V) := code (s u)
  let B (i : E) := code (Dual.block a b G s i)
  let C (i : E) := code (watch a b (G.take i))
  let S : Table D a b K :=
    ⟨dep,F.action ws dep 0,Table.ground _,fun _ h => ite_eq_right h⟩
  have clash (j k : E) (hj : Dual.block a b G s j = p ++ F.left)
      (hk : Dual.block a b G s k = p ++ F.right) :
      B j = .arr (B k) (Fan.name K) := by
    have size := limit _ (old (listed all k).1)
    rw [hk] at size
    unfold B code
    rw [hj,hk,F.force p size]
  have wire : Wiring G v n t A B C := by
    refine ⟨fun _ => Fork.code_fits _,fun _ => Fork.code_fits _,
      fun _ => Fork.code_fits _,?_,?_⟩
    · intro u
      rcases ground u with zero|⟨i,hi,start|⟨lt,_,eq⟩⟩
      · exact .inl (by unfold A code; rw [zero,F.zero]; rfl)
      · exact .inr ⟨i,hi,.inl (congrArg code start)⟩
      · exact .inr ⟨i,hi,.inr ⟨lt,congrArg code eq⟩⟩
    · rcases order with ⟨l,r⟩|⟨l,r⟩
      · exact ⟨e,he,.inr ⟨f,hf,clash e f l r⟩⟩
      · exact ⟨f,hf,.inr ⟨e,he,clash f e l r⟩⟩
  apply wire.compile fin ports S
  · exact fun i use => Dual.balance all S code (F.zero ws n)
      (fun u _ h => Fork.peel dep limit u (old h)) i (ok i use)
  · intro i
    have h : Fork.Known ws (watch a b (G.take i) ++ []) := taking all i
    have eq := Fork.peel (r := 0) dep limit (G.take i) h
    rw [List.append_nil,F.zero] at eq
    exact eq

theorem conflict (fin : FiniteGraph V) (ports : FiniteGraph E)
    (dep : D.dep a b) (ground : ∀ u, Grounded a b G s t u)
    (bad : Conflict a b G s v) : Counter D G := by
  classical
  by_cases ok : ∀ e, Used G e → Matches a b G s e
  · rcases bad with ⟨i,hi,no⟩|⟨i,hi,j,hj,_,_,diff⟩
    · exact False.elim (no (ok i ⟨v,hi⟩))
    · exact split fin ports dep ground ok hi hj diff
  obtain ⟨i,fail⟩ := Classical.not_forall.mp ok
  have used : Used G i := Classical.byContradiction fun no =>
    fail (fun h => False.elim (no h))
  obtain ⟨u,hu⟩ := used
  exact mismatch fin ports dep ground hu (fun h => fail (fun _ => h))

end TLCA12.Offset.Cyclic
