import TLCA12.DualSingle

/-! Exact composition criterion for arbitrary giving and taking words.
Each reverse implication already follows by testing total normal
labellings with literal equations. -/
namespace TLCA12.Offset.Dual
open FomegaCollapse Scheme Network

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {G : Diagram V E X} {r : Nat}

theorem conflict (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    {a b : X} {s : V → List X} {v : V}
    (dep : D.dep a b) (supply : ∀ u, Supply a b G s u) (c : Conflict a b G s v) :
    Failure D G := by
  rcases c with ⟨e,he,bad⟩|⟨e,he,f,hf,me,mf,diff⟩
  · exact Single.failure fin ports ac dep supply he bad
  · exact fork fin ports ac dep supply he hf me mf diff

theorem failure (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ac : Acyclic G.d) (bad : ¬ Projected D G) : Failure D G := by
  obtain ⟨_,_,_,_,dep,supply,c⟩ := obstruction fin ac bad
  exact conflict fin ports ac dep supply c

omit [DecidableEq X] in
theorem noFailure (h : Schedulable D G) : ¬ Failure D G := by
  rintro ⟨_,_,sol,no⟩
  exact no ((Offset.iff_order h).mp (sol 0).test).omega

/-- The projections need no consistency checks across pairs. -/
theorem schedule_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d) :
    Schedulable D G ↔ Projected D G :=
  ⟨fun h => Classical.byContradiction fun no => noFailure h (failure fin ports ac no),
    synchronize fin ac⟩

/-- Every choice among longest blocks gives the same verdict. -/
theorem greedy (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d) :
    Projected D G ↔
      ∀ a b, D.dep a b → ∀ s, (∀ u, Longest a b G s u) → ∀ v, ¬ Conflict a b G s v := by
  constructor
  · intro ok a b dep s longestAt v bad
    exact noFailure (synchronize fin ac ok)
      (conflict fin ports ac dep (fun u => (longestAt u).1) bad)
  · intro test a b dep
    obtain ⟨s,best⟩ := longest fin ac a b
    exact ⟨s,fun v => ready (best v) (test a b dep s best v)⟩

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    (R : (V → Option Tm) → Prop)
    (lo : ∀ p, Literal D r G p → R p) (hi : ∀ p, R p → At D r G p) :
    (∀ p, R p ↔ AtOrder r G.d p) ↔ Projected D G := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,ok,no⟩ := failure fin ports ac bad
    exact no ((eq _).mp (lo _ (ok r))).omega
  · intro good p
    exact ⟨fun h => (Offset.iff_order (synchronize fin ac good)).mp (hi p h),
      fun h => lo p (Literal.ordinary D h)⟩

theorem normalTest (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    (r : Nat) : (∀ t : V → Tm, (∀ v, (t v).Normal) →
      Literal D r G (fun v => some (t v)) → Unbounded G.d (fun v => some (t v))) ↔
      Projected D G := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨t,nm,ok,no⟩ := failure fin ports ac bad
    exact no (h t nm (ok r))
  · intro good _ _ ok
    exact ((Offset.iff_order (synchronize fin ac good)).mp ok.test).omega

/-- Ordinary descent for a single finite target order, testing only
literal equations and total normal labellings, forces both conditions. -/
theorem necessary (fin : FiniteGraph V) (ports : FiniteGraph E)
    (lower : ∀ t : V → Tm, (∀ v, (t v).Normal) →
      (∃ i, Literal D i G (fun v => some (t v))) →
      AtOrder r G.d (fun v => some (t v))) :
    Acyclic G.d ∧ Projected D G := by
  have ac : Acyclic G.d := by
    apply Classical.byContradiction
    intro cyc
    obtain ⟨t,nm,h⟩ := Network.hierarchy cyc r
    have ok := (h (r+1)).mpr (Nat.lt_succ_self _)
    exact Nat.lt_irrefl _ ((h r).mp (lower t nm ⟨_,Literal.ordinary D ok⟩))
  exact ⟨ac,(normalTest fin ports ac 0).mp fun t nm ok => (lower t nm ⟨0,ok⟩).omega⟩

theorem descent (fin : FiniteGraph V) (ports : FiniteGraph E)
    (hr : 1 ≤ r) (R : Requirement V)
    (lo : ∀ i p, Literal D i G p → R i p)
    (hi : ∀ i p, R i p → At D i G p) :
    (∀ p, (∃ i, R i p) → AtOrder r G.d p) ↔ Acyclic G.d ∧ Projected D G := by
  constructor
  · intro lower
    apply necessary (r := r) fin ports
    rintro t _ ⟨i,ok⟩
    exact lower _ ⟨i,lo i _ ok⟩
  · rintro ⟨ac,proj⟩ p ⟨i,ok⟩
    have sol := (Offset.iff_order (synchronize fin ac proj)).mp (hi i p ok)
    exact (Network.classification fin hr).mpr ac p sol.omega

theorem normalDescent (fin : FiniteGraph V) (ports : FiniteGraph E) (hr : 1 ≤ r) :
    (∀ t : V → Tm, (∀ v, (t v).Normal) →
      (∃ i, Literal D i G (fun v => some (t v))) →
      AtOrder r G.d (fun v => some (t v))) ↔ Acyclic G.d ∧ Projected D G := by
  refine ⟨necessary fin ports,fun good _ _ h => ?_⟩
  exact (descent fin ports hr (fun i p => Literal D i G p) (fun _ _ h => h)
    (fun _ _ h => h.test)).mpr good _ h

end TLCA12.Offset.Dual
