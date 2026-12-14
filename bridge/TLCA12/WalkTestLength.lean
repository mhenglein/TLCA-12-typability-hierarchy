import TLCA12.WalkTestCriterion

/-! Testing a length k > 0 also tests whether a longer path exists.
A witness for the length test consists of all lists over a port enumeration. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open LongPath
variable {es : List E} {k : Nat}

def lists (es : List E) : Nat → List (List E)
  | 0 => [[]]
  | n+1 => es.flatMap (fun e => (lists es n).map (List.cons e))

theorem length_iff (all : ∀ e, e ∈ es) :
    p ∈ lists es k ↔ p.length = k := by
  induction k generalizing p with
  | zero => simp [lists]
  | succ k ih =>
    cases p <;> simp [lists,List.mem_flatMap,ih,all]

def Short (D : Alphabet X) (G : Diagram V E X) (k : Nat) :=
  ∀ p, feasible D G p → p.length < k

theorem truncate (h : feasible D G p) (le : k ≤ p.length) :
    ∃ q, q.length = k ∧ feasible D G q := by
  obtain ⟨u,v,s,t,path,run⟩ := h
  obtain ⟨z,hz⟩ := path.take k
  have split : Path D G.give G.take (p.take k ++ p.drop k) s t := by simpa using run
  obtain ⟨m,first,_⟩ := concat.mp split
  exact ⟨p.take k,by simp [Nat.min_eq_left le],u,z,s,m,hz,first⟩

theorem short_iff (all : ∀ e, e ∈ es) :
    Short D G k ↔ ∀ p ∈ lists es k, ¬ feasible D G p := by
  constructor
  · intro h p hp fp
    exact Nat.ne_of_lt (h p fp) ((length_iff all).mp hp)
  · intro h p fp
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨q,l,f⟩ := truncate fp ge
    exact h q ((length_iff all).mpr l) f

variable [DecidableEq E] [DecidableEq X]

theorem length_test (all : ∀ e, e ∈ es) (pos : 0 < k) :
    At D r G (test G (lists es k)) ↔ Short D G k := by
  have fin : PairShape.Probe.FiniteInputs G :=
    ⟨es.map G.take,fun e => List.mem_map.mpr ⟨_,all e,rfl⟩⟩
  have ne : [] ∉ lists es k := fun h => Nat.ne_of_lt pos ((length_iff all).mp h)
  exact (criterion fin ne).trans (short_iff all).symm

theorem long_iff (all : ∀ e, e ∈ es) :
    Long D G ↔ ∀ n, ¬ At D r G (test G (lists es (n+1))) := by
  constructor
  · intro h n sol
    obtain ⟨u,v,p,s,t,l,path,run⟩ := h (n+1)
    have bound := (length_test all (Nat.zero_lt_succ _)).mp sol p ⟨u,v,s,t,path,run⟩
    exact (Nat.ne_of_lt bound) l
  · intro h n
    obtain ⟨p,feas,ge⟩ : ∃ p, feasible D G p ∧ n+1 ≤ p.length := by
      apply Classical.byContradiction
      intro no
      apply h n
      apply (length_test all (Nat.zero_lt_succ _)).mpr
      exact fun p hp => Nat.lt_of_not_ge (fun ge => no ⟨p,hp,ge⟩)
    obtain ⟨q,l,u,v,s,t,path,run⟩ := truncate feas (Nat.le_of_succ_le ge)
    exact ⟨u,v,q,s,t,l,path,run⟩

end TLCA12.Offset.WalkTest
