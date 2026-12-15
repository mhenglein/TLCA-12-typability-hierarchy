import TLCA12.WalkCertCheck

/-! Enumerate the graph of shared subexpressions. The order result
covers one existential variable test and the collected form of a
nonempty list. Neither conclusion tests fixed fillings. -/
namespace TLCA12.Offset.Pattern.WalkCert
variable {X : Type} {ps : Pairs X} {n : Nat}

def forkOf (ps : Pairs X) : ps.Vertex → Option (Fork ps.Vertex)
  | ⟨.hole _,_⟩ => none
  | ⟨.arr _ _,h⟩ =>
    some (⟨_,h⟩,⟨_,(Pairs.children h).1⟩,⟨_,(Pairs.children h).2⟩)

def compile (ps : Pairs X) : Input ps.Vertex where
  forks := ps.nodes.attach.filterMap (forkOf ps)
  asks := ps.attach.map fun p =>
    (⟨p.val.1,(Pairs.roots p.property).1⟩,⟨p.val.2,(Pairs.roots p.property).2⟩)

theorem compiled (ps : Pairs X) : (compile ps).graph = ps.graph := by
  have l : (compile ps).graph.fork = ps.graph.fork := by
    funext x a b
    apply propext
    change (x,a,b) ∈ ps.nodes.attach.filterMap (forkOf ps) ↔ x.val = .arr a.val b.val
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨u,h⟩,_,p⟩
      cases u with
      | hole => contradiction
      | arr c d =>
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj p)
        rfl
    · intro eq
      refine ⟨x,List.mem_attach _ _,?_⟩
      obtain ⟨u,h⟩ := x
      change u = _ at eq
      subst u
      rfl
  have r : (compile ps).graph.ask = ps.graph.ask := by
    funext x y
    apply propext
    change (x,y) ∈ (compile ps).asks ↔ (x.val,y.val) ∈ ps
    constructor
    · intro p
      obtain ⟨⟨⟨a,b⟩,mem⟩,_,eq⟩ := List.mem_map.mp p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact mem
    · exact fun p => List.mem_map.mpr ⟨⟨_,p⟩,List.mem_attach _ _,rfl⟩
  exact (congrArg (fun z => Graph.mk z (compile ps).graph.ask) l).trans
    (congrArg (Graph.mk ps.graph.fork) r)

theorem patterns [DecidableEq ps.Vertex] {e : Evidence ps.Vertex}
    (ok : check (compile ps) n e = true) (r : Nat) : ps.Solvable r ↔ e.allows r := by
  rw [Pairs.equivalent,← compiled]
  exact sound (List.mem_attach _) ok r

theorem single (a b : Form X) [DecidableEq (Pairs.Vertex [(a,b)])]
    {e : Evidence (Pairs.Vertex [(a,b)])}
    (ok : check (compile [(a,b)]) n e = true) (r : Nat) :
    Pairs.Test a b r ↔ e.allows r :=
  Pairs.test.trans (patterns ok r)

theorem collected [DecidableEq ps.Vertex] {e : Evidence ps.Vertex} {a b : Form X}
    (p : (a,b) ∈ ps) (ok : check (compile ps) n e = true) (r : Nat) :
    Pairs.Test (Pairs.spine Prod.fst a ps) (Pairs.spine Prod.snd b ps) r ↔ e.allows r :=
  (Pairs.collect p).trans (patterns ok r)

end TLCA12.Offset.Pattern.WalkCert
