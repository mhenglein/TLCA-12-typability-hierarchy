import TLCA12.FoldLap

/-! Project any selected circuit of any layout to a closed walk
on real slots. A finite expansion cannot introduce a new sequence
of comparisons that was unavailable on the underlying graph. -/
namespace TLCA12.Offset.Fold.Layout
open Network Scheme Return
variable {X V E : Type} {G : Diagram V E X} {p : Layout G}

private theorem enumerate (c : Selection p.expand) {es : List p.Pin} {v : p.Cell}
    (seg : c.Segment es v) :
    ∃ (n : Nat) (f : Nat → p.Cell),
      f 0 = c.c.root ∧ f n = v ∧
      (∀ i, i ≤ n → c.c.live (f i)) ∧
      (∀ i, i < n → c.c.parent (f (i+1)) = f i) ∧
      es = (List.range (n+1)).map (fun i => c.edge (f i)) := by
  induction seg with
  | start => exact ⟨0,fun _ => c.c.root,rfl,rfl,fun _ _ => c.c.start,by simp,rfl⟩
  | @next v es hv _ _ ih =>
    obtain ⟨n,f,first,last,active,step,rfl⟩ := ih
    let g (i : Nat) := if i ≤ n then f i else v
    have old (i) (hi : i ≤ n) : g i = f i := ite_eq_left hi
    have new : g (n+1) = v := ite_eq_right (by omega)
    refine ⟨n+1,g,(old _ (Nat.zero_le _)).trans first,new,?_,?_,?_⟩
    · intro i hi
      by_cases le : i ≤ n
      · rw [old i le]
        exact active i le
      · rwa [show i = n+1 by omega,new]
    · intro i hi
      rw [old i (by omega)]
      by_cases lt : i < n
      · rw [old _ (by omega)]
        exact step i lt
      · rw [show i = n by omega,new,last]
    · have ran : List.range (n+1+1) = List.range (n+1) ++ [n+1] := List.range_succ
      rw [ran,List.map_append,List.map_singleton,new]
      apply congrArg (fun l => l ++ [c.edge v])
      apply List.map_congr_left
      intro i hi
      rw [old _ (Nat.lt_succ_iff.mp (List.mem_range.mp hi))]

def original (p : Layout G) (e : p.Pin) := p.port e.1 e.2

private theorem chosen (c : Selection p.expand) (v : p.Cell) (hv : c.c.live v) :
    (c.edge v).1 = v.1 := by
  have mem := List.mem_of_getElem? (c.get v hv)
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
  rw [← eq]

theorem project_lap (c : Selection p.expand) {es : List p.Pin} (lap : c.Lap es) :
    ∃ w : Tour G, w.ports = es.map p.original := by
  obtain ⟨n,f,first,last,live,step,rfl⟩ := enumerate c lap
  let e (i) := c.edge (f i)
  have atSlot (i) (hi : i ≤ n) :
      (G.slots (f i).1)[p.slot (e i).1 (e i).2]? = some (p.original (e i)) := by
    have eq : (e i).1 = (f i).1 := chosen c _ (live i hi)
    rw [← eq]
    exact p.get _ _
  have link (i) (hi : i ≤ n) : G.src (p.original (e i)) = (f (prev n i)).1 := by
    have parent : c.c.parent (f i) = f (prev n i) := by
      cases i with
      | zero => rw [first,prev,last]
      | succ i => exact step i (by omega)
    exact congrArg Sigma.fst ((c.src _ (live i hi)).trans parent)
  refine ⟨⟨n,fun i => (f i).1,fun i => p.original (e i),
    fun i => p.slot (e i).1 (e i).2,atSlot,link⟩,?_⟩
  rw [List.map_map]
  rfl

private theorem path {D : Alphabet X} {s t : List X} {es : List p.Pin}
    (h : Path D p.expand.give p.expand.take es s t) :
    Path D G.give G.take (es.map p.original) s t := by
  induction es generalizing s with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨x,head,rest⟩ := h
    exact ⟨x,head,ih rest⟩

theorem feedback_iff (D : Alphabet X) (G : Diagram V E X) :
    (∃ p : Layout G, Feedback D p.expand) ↔
    ∃ w : Tour G, Twice D G.give G.take w.ports := by
  constructor
  · rintro ⟨p,c,es,lap,s,m,t,l,r⟩
    obtain ⟨w,eq⟩ := project_lap c lap
    refine ⟨w,?_⟩
    rw [eq]
    exact ⟨s,m,t,path l,path r⟩
  · rintro ⟨w,run⟩
    exact ⟨w.layout,w.feedback run⟩

end TLCA12.Offset.Fold.Layout
