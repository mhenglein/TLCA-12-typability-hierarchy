import TLCA12.RayTestAction

/-! A failed deterministic subsystem yields a total normal program.
The construction covers every port, including those with no clients. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X] {R : V → E → Prop} {U : V → Prop} {m : V → Tm}

def Acts (G : Diagram V E X) (x : X) (R : V → E → Prop)
    (U : V → Prop) (m : V → Tm) :=
  ∀ v, (U v → ∃ e i, R v e ∧ U (G.src e) ∧ (G.slots v)[i]? = some e ∧
      m v = test ((G.take e).count x) ((G.give e).count x) i) ∧
    (¬ U v → m v = Network.identity)

theorem program (x : X) (h : Uses G R) (back : ∀ v, U v → ∃ e, R v e ∧ U (G.src e)) :
    ∃ m, Acts G x R U m := by
  classical
  have pick (v : V) : ∃ y : Tm,
      (U v → ∃ e i, R v e ∧ U (G.src e) ∧ (G.slots v)[i]? = some e ∧
      y = test ((G.take e).count x) ((G.give e).count x) i) ∧
      (¬ U v → y = Network.identity) := by
    by_cases a : U v
    · obtain ⟨e,r,g⟩ := back v a
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (h _ _ r)
      exact ⟨_,fun _ => ⟨e,i,r,g,hi,rfl⟩,fun no => False.elim (no a)⟩
    · exact ⟨_,fun b => False.elim (a b),fun _ => rfl⟩
  exact Classical.axiomOfChoice pick

theorem Acts.literal (h : Acts G x R U m) (D : Alphabet X)
    (cap : ∀ e, (G.take e).count x ≤ n) (r : Nat) :
    Dual.Literal D r G (fun v => some (m v)) := by
  classical
  let A v := if U v then spine n else Fan.name [.star]
  let B e := if U (G.src e) then
    spine (n - (G.take e).count x + (G.give e).count x) else Fan.name [.star]
  refine ⟨[.star],action D x r,A,B,?_,?_,?_,?_⟩
  · intro v
    unfold A; split
    · exact fits _ _
    · exact Fan.good _ _
  · intro e
    unfold B; split
    · exact fits _ _
    · exact Fan.good _ _
  · intro v z hv
    cases hv
    by_cases a : U v
    · obtain ⟨e,i,_,b,he,eq⟩ := (h v).1 a
      rw [eq,show A v = spine n from ite_eq_left a]
      have get : ((G.slots v).map B)[i]? =
          some (spine (n - (G.take e).count x + (G.give e).count x)) := by simp [he,B,b]
      have l := typed (i := i) (Γ := (G.slots v).map B) (k := n - (G.take e).count x)
        (a := (G.give e).count x) ((G.take e).count x) r (.var get (fits _ _))
      rwa [Nat.sub_add_cancel (cap e)] at l
    · rw [(h v).2 a,show A v = Fan.name [.star] from ite_eq_right a]
      exact ident _ _
  · intro e
    by_cases a : U (G.src e)
    · simp only [A,B,ite_eq_left a,RayTest.add]
      have := cap e
      congr 1
      omega
    · simp only [A,B,ite_eq_right a,fixed]

theorem Acts.reject (h : Acts G x R U m) (det : Single R)
    (no : ¬ ∃ k, ∀ v, U v → ∀ e, R v e → Cost G x k v e) :
    ¬ Unbounded G.d (fun v => some (m v)) := by
  rintro ⟨K,A,sol⟩
  apply no
  refine ⟨fun v => Spine.value (A v),?_⟩
  intro v a e he
  obtain ⟨f,i,r,_,g,eq⟩ := (h v).1 a
  obtain rfl := det v f e r he
  obtain ⟨_,q⟩ := (sol v (m v) rfl).finite_order
  rw [eq] at q
  exact MinBound.balance q (A := A (G.src f)) (i := i) (by simp [Diagram.d,g]) (head _ _ _)

theorem counter (D : Alphabet X) (cap : ∀ e, (G.take e).count x ≤ n)
    (h : Uses G R) (det : Single R) (no : ¬ Solved G x R) :
    Cyclic.Counter D G := by
  obtain ⟨U,back,fail⟩ := core det no
  obtain ⟨m,a⟩ := program x h back
  refine ⟨m,?_,a.literal D cap,a.reject det fail⟩
  intro v
  by_cases b : U v
  · obtain ⟨_,_,_,_,_,eq⟩ := (a v).1 b
    rw [eq]
    exact normal _ _ _
  · rw [(a v).2 b]
    trivial

end TLCA12.Offset.RayTest
