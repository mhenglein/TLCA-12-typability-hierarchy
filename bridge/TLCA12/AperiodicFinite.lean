import TLCA12.AperiodicStay

/-! All complete nonempty finite controllers produce a hierarchy,
regardless of whether the periodic orbit problem has a positive answer. -/
namespace TLCA12.Offset.Aperiodic
open FomegaCollapse Scheme Network Return LongPath Fold

variable {V A : Type}

theorem finite_list (vs : List V) (all : ∀ v, v ∈ vs) : FiniteGraph V := by
  classical
  suffices ∀ xs : List V, ∃ ys : List V, ys.Nodup ∧ ∀ v ∈ xs, v ∈ ys by
    obtain ⟨ys,nd,m⟩ := this vs
    exact ⟨ys,nd,fun v => m _ (all v)⟩
  intro xs
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,m⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|k
      · exact h
      · exact m _ k
    · refine ⟨x::ys,List.nodup_cons.mpr ⟨h,nd⟩,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|k
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (m _ k)

def pairs (vs : List V) (alphabet : List A) := vs.flatMap fun v => alphabet.map (Prod.mk v)

theorem pairs_all {vs : List V} {alphabet : List A} (v : ∀ x, x ∈ vs) (a : ∀ x, x ∈ alphabet) :
    ∀ e, e ∈ pairs vs alphabet := by
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,v x,List.mem_map.mpr ⟨y,a y,rfl⟩⟩

variable [DecidableEq V] [DecidableEq A]

def Orders (G : Diagram V (V × A) (Letter A)) :=
  ∀ j, (∀ v, (labels G.d j v).Normal) ∧ Threshold (stacks A) G j (labels G.d j)

theorem Machine.orders (M : Machine V A) (ports : List (V × A))
    (all : ∀ e, e ∈ ports) (v : V) (a : A) : Orders (M.graph ports) := by
  have vertices : FiniteGraph V :=
    finite_list (ports.map Prod.fst) (fun x => List.mem_map.mpr ⟨(x,a),all _,rfl⟩)
  exact LongPath.hierarchy vertices (finite_list ports all)
    (M.long ports all (v,fun _ _ => a))

omit [DecidableEq A] in
theorem Machine.single (M : Machine V A) (ports : List (V × A)) (e : V × A) :
    ((M.graph ports).give e).length = 1 ∧ ((M.graph ports).take e).length = 1 ∧
      Apart (stacks A) ((M.graph ports).give e) ((M.graph ports).take e) := by
  refine ⟨rfl,rfl,?_⟩
  simp [Apart,stacks,graph]

def Table.ports (vs : List V) (alphabet : List A) :=
  pairs (vs.map Sum.inl ++ (pairs vs alphabet).map Sum.inr) alphabet

omit [DecidableEq V] [DecidableEq A] in
theorem Table.all {vs : List V} {alphabet : List A} (v : ∀ x, x ∈ vs) (a : ∀ x, x ∈ alphabet) :
    ∀ e, e ∈ Table.ports vs alphabet := by
  apply pairs_all _ a
  intro x
  cases x with
  | inl y => exact List.mem_append_left _ (List.mem_map.mpr ⟨y,v y,rfl⟩)
  | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y,pairs_all v a y,rfl⟩)

/-- The graph is computed solely from the finite table and its
enumerations. The same graph gives all three conclusions. -/
theorem Table.reduction (T : Table V A) {vs : List V} {alphabet : List A}
    (v : ∀ x, x ∈ vs) (a : ∀ x, x ∈ alphabet) (x : V) (b : A) :
    let G := T.machine.graph (Table.ports vs alphabet)
    Long (stacks A) G ∧ Orders G ∧
      ((∃ w : Tour G, Twice (stacks A) G.give G.take w.ports) ↔ T.Periodic) :=
  ⟨T.machine.long _ (Table.all v a) (.inl x,fun _ _ => b),
    T.machine.orders _ (Table.all v a) (.inl x) b,T.tour_iff _ (Table.all v a)⟩

end TLCA12.Offset.Aperiodic
