import TLCA12.RayTestReindex

/-! Every pair can be tested with only finitely many nonempty
input lists. A failed deterministic choice needs no branching at all. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable {R : V → E → Prop}

theorem down (h : Pairs D G) : Pairs D (trim G R) := by
  have lift {u v p} (a : LongPath.Route (trim G R) u p v) : LongPath.Route G u p v := by
    induction a with
    | nil => exact .nil _
    | cons m _ ih => exact .cons (slot.mp m).1 ih
  rintro p q ⟨u,w,v,b,c⟩
  exact h p q ⟨u,w,v,lift b,lift c⟩

def Inside (ws : List V) (v : V) (_e : E) := v ∈ ws

theorem finiteRoute (g : LongPath.Route G u p v) :
    ∃ vs : List V, ∀ ws, (∀ z ∈ vs, z ∈ ws) → LongPath.Route (trim G (Inside ws)) u p v := by
  induction g with
  | nil => exact ⟨[],fun _ _ => .nil _⟩
  | @cons w _ _ _ a _ ih =>
    obtain ⟨vs,b⟩ := ih
    exact ⟨w::vs,fun ws c => .cons (slot.mpr ⟨a,c w List.mem_cons_self⟩)
      (b ws (fun z m => c z (List.mem_cons_of_mem w m)))⟩

theorem finitePairs (all : ∀ ws : List V, Pairs D (trim G (Inside ws))) : Pairs D G := by
  rintro p q ⟨u,w,v,a,b⟩
  obtain ⟨xs,l⟩ := finiteRoute a
  obtain ⟨ys,r⟩ := finiteRoute b
  exact all (xs ++ ys) p q ⟨u,w,v,l _ (fun _ m => List.mem_append_left _ m),
    r _ (fun _ m => List.mem_append_right _ m)⟩

def Small (R : V → E → Prop) :=
  (∃ ws : List V, ∀ v e, R v e → v ∈ ws) ∨ Single R

theorem Small.few (a : Small R) : Few (trim G R) := by
  intro v
  rcases a with ⟨ws,b⟩|s
  · refine ⟨ws,?_⟩
    rintro u _ ⟨e,_,m,_,_⟩
    exact b u e (slot.mp m).2
  · refine ⟨[],?_⟩
    rintro u _ ⟨e,f,m,n,ne⟩
    exact False.elim (ne (congrArg _ (s _ _ _ (slot.mp m).2 (slot.mp n).2)))

theorem Small.mono {Q : V → E → Prop} (a : Small R) (h : ∀ v e, Q v e → R v e) :
    Small Q := by
  rcases a with ⟨ws,b⟩|s
  · exact .inl ⟨ws,fun v e m => b v e (h v e m)⟩
  · exact .inr (fun v e f m n => s v e f (h v e m) (h v f n))

variable [DecidableEq X]

def Agreement (D : Alphabet X) (G : Diagram V E X) :=
  Pairs D G ∧ ∀ x, Policies G x

theorem reduced (fin : FiniteInputs G) :
    Agreement D G ↔ ∀ R, Small R → Schedulable D (trim G R) := by
  constructor
  · rintro ⟨pairs,h⟩ R w
    apply (RayTest.schedule_iff (G := trim G R) fin).mpr
    refine ⟨down pairs,fun x => (policies_iff (w.few (G := G))).mp ?_⟩
    exact fun Q used => h x Q (fun v e a => (slot.mp (used v e a)).1)
  · intro all
    constructor
    · apply finitePairs
      intro ws
      exact ((RayTest.schedule_iff (G := trim G (Inside ws)) fin).mp
        (all _ (.inl ⟨ws,fun _ _ a => a⟩))).1
    · intro x R used det
      obtain ⟨k,b⟩ := needed (all R (.inr det)) x
      exact ⟨k,fun v e a => b v e (slot.mpr ⟨used v e a,a⟩)⟩

end TLCA12.Offset.RayTest
