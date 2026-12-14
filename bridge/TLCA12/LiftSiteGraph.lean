import TLCA12.FacesCriterion

/-! Words of one color can overlap. Put one copy of each vertex
at each color, retaining its actual comparisons for the schedule.
The second diagram below replaces the comparisons by color letters. -/
namespace TLCA12.Offset.LiftSite
open Scheme Palette Network Return LongPath

variable {V E X C : Type} {D : Alphabet X} {G : Diagram V E X}

structure Mark (G : Diagram V E X) (C : Type) where
  send : E → C
  recv : E → C

def letters (C : Type) : Alphabet C :=
  ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩

namespace Mark
variable (m : Mark G C)

def simple : Diagram V E C :=
  ⟨G.slots,G.src,fun e => [m.send e],fun e => [m.recv e]⟩

def code : Codes m.simple C :=
  ⟨fun c => [c],m.send,m.recv,fun _ => rfl,fun _ => rfl⟩

/-- Every pair of consecutive occurrences must meet at one color.
The stronger hypothesis on all endpoints is used for interpolation. -/
def Junctions [DecidableEq X] (D : Alphabet X) :=
  ∀ e f, e ∈ G.slots (G.src f) → Compatible D (G.take e) (G.give f) → m.recv e = m.send f

def demands (es : List E) : List (List X × C) :=
  es.flatMap fun e => [(G.give e,m.send e),(G.take e,m.recv e)]

/-- Incompatible sets of words can be assigned different projections. -/
def Matches [DecidableEq X] (D : Alphabet X) :=
  ∀ es u c, (u,c) ∈ m.demands es → ∀ v d, (v,d) ∈ m.demands es →
    Compatible D u v → c = d

variable [DecidableEq C]

def sites : Diagram (V × C) E X where
  slots z := (G.slots z.1).filter fun e => m.recv e == z.2
  src e := (G.src e,m.send e)
  give := G.give
  take := G.take

theorem graph : m.sites.d = m.code.graph := rfl

theorem separate : m.code.Separate (letters C) := by
  intro c d ok
  have h : Comparable [c] [d] := by
    simpa [code,watch] using ok c d trivial
  rcases h with ⟨l,h⟩ | ⟨l,h⟩ <;> simp at h
  · exact h.1
  · exact h.1.symm

variable {m}
theorem atPort {s : V × C → List X} (ok : ∀ z, Aligned D m.sites s z)
    {v : V} {e : E} (h : e ∈ G.slots v) :
    ∃ w z, Same D (s (v,m.recv e)) (G.take e ++ w) ∧
      Same D (G.give e ++ w) (s (G.src e,m.send e) ++ z) :=
  ok (v,m.recv e) e (List.mem_filter.mpr ⟨h,beq_self_eq_true _⟩)

theorem path {s : V × C → List X} (ok : ∀ z, Aligned D m.sites s z)
    {a b : V × C} {k : Nat} (h : Walk m.sites.d a b k) (q : List X) :
    ∃ es p, es.length = k ∧ LongPath.Route G a.1 es b.1 ∧
      Path D G.give G.take es (s a ++ p) (s b ++ q) := by
  induction h generalizing q with
  | nil => exact ⟨[],q,rfl,.nil _,.refl _⟩
  | @snoc u v n _ step ih =>
    obtain ⟨e,used,eq,rfl⟩ := (m.code.step).mp step
    obtain ⟨w,z,target,start⟩ := atPort ok used
    change m.recv e = v.2 at eq
    rw [eq] at target
    obtain ⟨es,p,len,route,run⟩ := ih (z ++ q)
    refine ⟨es ++ [e],p,by simp [len],route.append (.cons used (.nil _)),
      concat.mpr ⟨_,run,s v ++ q,⟨w ++ q,?_,?_⟩,.refl _⟩⟩
    · simpa [code,simple] using start.symm.post q
    · simpa using target.post q

theorem unbounded (ok : Schedulable D m.sites) (cyc : ¬ Acyclic m.sites.d) :
    Long D G := by
  obtain ⟨s,hs⟩ := ok
  obtain ⟨c⟩ := circuit cyc
  have many (j : Nat) (y : V × C) (live : c.live y) :
      ∃ x, Walk m.sites.d x y j := by
    induction j generalizing y with
    | zero => exact ⟨_,.nil⟩
    | succ j ih =>
      obtain ⟨x,w⟩ := ih _ (c.link y live).2
      exact ⟨x,.snoc w (c.link y live).1⟩
  intro j
  obtain ⟨x,h⟩ := many j c.root c.start
  obtain ⟨es,p,len,route,run⟩ := path hs h []
  exact ⟨_,_,_,_,_,len,route,run⟩

end Mark
end TLCA12.Offset.LiftSite
