import TLCA12.PaletteGroups

/-! A single receiving vertex per port suffices for an exact criterion.
Repeated positions in its input list are allowed. A port with no user
is sent to a separate sink so its comparison is still checked. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Adapter

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {b r : Nat} {l : Codes G C}

def Local (G : Diagram V E X) :=
  ∀ e v w, e ∈ G.slots v → e ∈ G.slots w → v = w

namespace Groups
variable (a : Groups G b)

def Faithful :=
  (∀ v w, a.block v = a.block w → v = w) ∧
  ∀ e v, a.owner e = a.block v → e ∈ G.slots v

theorem make (vs : Table V) (loc : Local G) :
    ∃ a : Groups G vs.n, a.Faithful := by
  classical
  let dest (e : E) : Option V :=
    if h : ∃ v, e ∈ G.slots v then some (Classical.choose h) else none
  have exact_dest (e : E) (v : V) : dest e = some v ↔ e ∈ G.slots v := by
    unfold dest
    split
    next h =>
      constructor
      · intro eq
        rw [← Option.some.inj eq]
        exact Classical.choose_spec h
      · intro mem
        exact congrArg some (loc _ _ _ (Classical.choose_spec h) mem)
    next no => exact ⟨by intro e; contradiction,fun h => (no ⟨v,h⟩).elim⟩
  have inj {x y} (e : vs.index x = vs.index y) : x = y := by
    simpa only [vs.read] using congrArg vs.item e
  refine ⟨⟨fun v => vs.index (some v),fun e => vs.index (dest e),
    fun v e mem => congrArg vs.index ((exact_dest e v).mpr mem)⟩,?_,?_⟩
  · exact fun _ _ eq => Option.some.inj (inj eq)
  · exact fun e v eq => (exact_dest e v).mp (inj eq)

def copy (z : V × C) : Site C b := (a.block z.1,z.2)

variable [DecidableEq C] (vs : Table V) (es : Table E)

private theorem start_mem {x y : Site C b} {m : Nat}
    (h : Walk (deps (a.wire l vs es)) x y m) (pos : 0 < m) :
    ∃ u, x = a.copy u := by
  induction h with
  | nil => contradiction
  | @snoc u v n w edge ih =>
    cases n with
    | succ => exact ih (Nat.zero_lt_succ _)
    | zero =>
      cases w
      obtain ⟨e,eq,_⟩ := (a.feeds l vs es).mp edge
      exact ⟨(G.src e,l.send e),eq.symm⟩

private theorem pull (f : a.Faithful) {x y : Site C b} {m : Nat}
    (h : Walk (deps (a.wire l vs es)) x y m) (v : V × C) (atEnd : y = a.copy v) :
    ∃ u, x = a.copy u ∧ Walk l.graph u v m := by
  induction h generalizing v with
  | nil => exact ⟨v,atEnd,.nil⟩
  | @snoc z t n _ edge ih =>
    obtain ⟨e,ez,et⟩ := (a.feeds l vs es).mp edge
    obtain ⟨u,src,w⟩ := ih (G.src e,l.send e) ez.symm
    have finish := et.trans atEnd
    have mem := f.2 e v.1 (congrArg Prod.fst finish)
    exact ⟨u,src,.snoc w (l.step.mpr ⟨e,mem,congrArg Prod.snd finish,rfl⟩)⟩

theorem acyclic (f : a.Faithful) (ac : Acyclic l.graph) :
    Acyclic (deps (a.wire l vs es)) := by
  rintro x ⟨m,w⟩
  obtain ⟨v,e⟩ := a.start_mem vs es w (Nat.zero_lt_succ _)
  obtain ⟨u,h,path⟩ := a.pull vs es f w v e
  have eq := h.symm.trans e
  have snd : (a.copy u).2 = (a.copy v).2 := congrArg Prod.snd eq
  have same : u = v := Prod.ext (f.1 _ _ (congrArg Prod.fst eq)) snd
  subst u
  exact ac _ ⟨m,path⟩

theorem lower [DecidableEq X] (fin : FiniteGraph C) (sep : l.Separate D)
    (ac : Acyclic (deps (a.wire l vs es))) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r := by
  rintro p ⟨i,h⟩
  exact a.backward l vs es (transport fin ac sep hr (a.forward l vs es h))

end Groups

variable [DecidableEq C]

theorem necessary (fin : FiniteGraph V) (ports : FiniteGraph E) [DecidableEq X]
    (l : Codes G C) (down : NormalLowers (fun i => At D i G) r) :
    Acyclic l.graph := by
  apply Classical.byContradiction
  intro cyc
  exact LongPath.obstruct fin ports (l.long_of_cycle D cyc) (maximal D G) r down

variable [DecidableEq X]

theorem lower (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (loc : Local G) (sep : l.Separate D) (ac : Acyclic l.graph) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r := by
  obtain ⟨vs⟩ := table fin
  obtain ⟨es⟩ := table ports
  obtain ⟨a,faith⟩ := Groups.make vs loc
  exact a.lower vs es colors sep (a.acyclic vs es faith ac) hr

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (loc : Local G) (sep : l.Separate D) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic l.graph :=
  ⟨fun down => necessary fin ports l (D := D) (r := r)
    (fun t _ => down (fun v => some (t v))),fun ac => lower fin ports colors loc sep ac hr⟩

theorem normalCriterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (loc : Local G) (sep : l.Separate D) (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i G) r ↔ Acyclic l.graph :=
  ⟨necessary fin ports l,fun ac t _ => lower fin ports colors loc sep ac hr
    (fun v => some (t v))⟩

theorem bounded_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (loc : Local G) (sep : l.Separate D) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ ¬ LongPath.Long D G := by
  rw [criterion fin ports colors loc sep hr,Codes.long_iff sep fin colors,Classical.not_not]

end TLCA12.Offset.Palette
