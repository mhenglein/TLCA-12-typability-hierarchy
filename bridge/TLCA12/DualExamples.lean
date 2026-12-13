import TLCA12.Dual

/-! A chain has only one internal comparison. A single layer
requires just the pairwise comparisons among receiving words. -/
namespace TLCA12.Offset.Dual
open FomegaCollapse Scheme Network

variable {X : Type} [DecidableEq X] {D : Alphabet X} {x y u w : List X}

private theorem ports : FiniteGraph Bool :=
  ⟨[true,false],by decide,by intro b; cases b <;> simp⟩

/-- Edges from none to some false to some true. -/
def chain (x u y w : List X) : Diagram (Option Bool) Bool X where
  slots
    | none => []
    | some b => [b]
  src b := if b then some false else none
  give b := if b then y else x
  take b := if b then w else u

private theorem vertices : FiniteGraph (Option Bool) :=
  ⟨[none,some false,some true],by decide,by
    intro v
    cases v with
    | none => simp
    | some b => cases b <;> simp⟩

private def rank : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

omit [DecidableEq X] in
theorem chainAcyclic : Acyclic (chain x u y w).d := by
  have edge : ∀ i j, i ∈ (chain x u y w).d j → rank i < rank j := by
    intro i j h
    cases j with
    | none => simp [Diagram.d,chain] at h
    | some b =>
      cases b <;> simp [Diagram.d,chain] at h <;> subst i <;> decide
  have up {i j n} (p : Walk (chain x u y w).d i j n) : rank i + n ≤ rank j := by
    induction p with
    | nil => exact Nat.le_refl _
    | snoc _ e ih => exact Nat.lt_of_le_of_lt ih (edge _ _ e)
  rintro v ⟨n,p⟩
  have := up p
  omega

theorem chainFailure (x w : List X) (bad : ¬ Compatible D y u) :
    Failure D (chain x u y w) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro a b dep
  apply Classical.byContradiction
  intro mismatch
  let s : Option Bool → List X
    | some false => watch a b u
    | _ => []
  have supply : ∀ v, Supply a b (chain x u y w) s v := by
    rintro (_|(_|_))
    · exact .inl rfl
    · refine .inr ⟨false,by simp [chain],.inr List.nil_prefix,?_⟩
      simp [block,chain,s]
    · exact .inl rfl
  apply no
  exact Single.failure (v := some true) (e := true) vertices ports chainAcyclic
    dep supply (by simp [chain]) mismatch

theorem chainCriterion :
    Schedulable D (chain x u y w) ↔ Compatible D y u := by
  refine ⟨fun h => Classical.byContradiction fun bad =>
    noFailure h (chainFailure x w bad),?_⟩
  intro h
  obtain ⟨r,⟨t,eq⟩,_⟩ := residual h
  let s : Option Bool → List X
    | none => []
    | some false => u
    | some true => w ++ r
  refine ⟨s,?_⟩
  rintro (_|(_|_)) e he
  · simp [chain] at he
  · have he' : e = false := by simpa [chain] using he
    subst e
    exact ⟨[],x,by simp [s,chain]; exact .refl _,by simp [s,chain]; exact .refl _⟩
  · have he' : e = true := by simpa [chain] using he
    subst e
    exact ⟨r,t,.refl _,eq⟩

/-- A single layer permits repeated ports and shared suppliers. The
giving words do not enter the criterion, even when the vertices are
not supplied with a finite enumeration. -/
theorem layer {V E : Type} {G : Diagram V E X}
    (flat : ∀ v, ∀ e ∈ G.slots v, G.slots (G.src e) = []) :
    Schedulable D G ↔ ∀ v, ∀ e ∈ G.slots v, ∀ f ∈ G.slots v,
      Compatible D (G.take e) (G.take f) := by
  constructor
  · rintro ⟨s,ok⟩ v e he f hf a b dep
    have pre (i) (hi : i ∈ G.slots v) : watch a b (G.take i) <+: watch a b (s v) := by
      obtain ⟨z,_,eq,_⟩ := ok v i hi
      rw [eq.watch_eq dep]
      simp only [watch,List.filter_append]
      exact List.prefix_append _ _
    exact List.prefix_or_prefix_of_prefix (pre e he) (pre f hf)
  · intro h
    have step (v : V) : ∃ z, (G.slots v = [] → z = []) ∧
        ∀ e ∈ G.slots v, ∃ w, Same D z (G.take e ++ w) := by
      by_cases empty : G.slots v = []
      · exact ⟨[],fun _ => rfl,by simp [empty]⟩
      have all : ∀ u ∈ (G.slots v).map G.take, ∀ w ∈ (G.slots v).map G.take,
          Compatible D u w := by
        intro u hu w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
        exact h v i hi j hj
      obtain ⟨z,ok⟩ := commonList.mp all
      refine ⟨z,fun e => False.elim (empty e),fun e he => ?_⟩
      obtain ⟨w,eq⟩ := ok _ (List.mem_map_of_mem he)
      exact ⟨w,eq.symm⟩
    obtain ⟨s,info⟩ := Classical.axiomOfChoice step
    refine ⟨s,fun v e he => ?_⟩
    obtain ⟨w,eq⟩ := (info v).2 e he
    refine ⟨w,G.give e ++ w,eq,?_⟩
    rw [(info _).1 (flat v e he),List.nil_append]
    exact .refl _

/-- Concrete counterexample to ignoring giving words, in a chain
with only one incoming port per consumer. -/
theorem twoLetters : Failure Scheme.Checks.any
    (chain [] [false] [true] []) := by
  apply chainFailure
  intro h
  have bad := h false true trivial
  simp [Comparable,watch,List.cons_prefix_cons] at bad

end TLCA12.Offset.Dual
