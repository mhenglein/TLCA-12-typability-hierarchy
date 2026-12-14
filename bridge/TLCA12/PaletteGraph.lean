import TLCA12.LongPathPeriod

/-! Each code word names a vertex copy. If distinct code words have
no common right extension, meeting at a vertex forces the same copy.
Unused ports contribute no edges, and a shared port may contribute many. -/
namespace TLCA12.Offset.Palette
open Scheme Network Return LongPath

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}

structure Codes (G : Diagram V E X) (C : Type) where
  word : C → List X
  send : E → C
  recv : E → C
  give : ∀ e, G.give e = word (send e)
  take : ∀ e, G.take e = word (recv e)

namespace Codes

variable (p : Codes G C)

def Separate [DecidableEq X] (D : Alphabet X) :=
  ∀ i j, Compatible D (p.word i) (p.word j) → i = j

def graph [DecidableEq C] (z : V × C) : List (V × C) :=
  ((G.slots z.1).filter (fun e => p.recv e == z.2)).map (fun e => (G.src e,p.send e))

variable [DecidableEq C] {a b : V × C} {n : Nat}

theorem step :
    a ∈ p.graph b ↔ ∃ e ∈ G.slots b.1, p.recv e = b.2 ∧ (G.src e,p.send e) = a := by
  simp only [graph,List.mem_map,List.mem_filter,beq_iff_eq,and_assoc]

theorem path (D : Alphabet X) (h : Network.Walk p.graph a b n) :
    ∃ es, es.length = n ∧ LongPath.Route G a.1 es b.1 ∧
      Path D G.give G.take es (p.word a.2) (p.word b.2) := by
  induction h with
  | nil => exact ⟨[],rfl,.nil _,.refl _⟩
  | @snoc u v m _ edge ih =>
    obtain ⟨es,size,walk,run⟩ := ih
    obtain ⟨e,used,recv,rfl⟩ := (p.step).mp edge
    refine ⟨es ++ [e],by simp [size],walk.append (.cons used (.nil _)),
      concat.mpr ⟨_,run,p.word v.2,⟨[],?_,?_⟩,.refl _⟩⟩
    · rw [p.give,List.append_nil]
      exact .refl _
    · rw [p.take,recv,List.append_nil]
      exact .refl _

theorem long_of_cycle (D : Alphabet X) (h : ¬ Acyclic p.graph) : Long D G := by
  obtain ⟨c⟩ := circuit h
  have steps (j : Nat) (y : V × C) (live : c.live y) :
      ∃ x, Network.Walk p.graph x y j := by
    induction j generalizing y with
    | zero => exact ⟨_,.nil⟩
    | succ j ih =>
      obtain ⟨x,w⟩ := ih _ (c.link y live).2
      exact ⟨x,.snoc w (c.link y live).1⟩
  intro j
  obtain ⟨x,w⟩ := steps j c.root c.start
  obtain ⟨es,size,walk,run⟩ := p.path D w
  exact ⟨_,_,es,_,_,size,walk,run⟩

variable [DecidableEq X] {p}

theorem read (sep : p.Separate D) {v z : V} {es : List E} {s t : List X}
    (walk : LongPath.Route G v es z) (run : Path D G.give G.take es s t)
    {i : C} {w : List X} (start : Same D s (p.word i ++ w)) :
    ∃ j, Network.Walk p.graph (v,i) (z,j) es.length := by
  induction walk generalizing s i w with
  | nil => exact ⟨_,.nil⟩
  | @cons u z e es used _ ih =>
    obtain ⟨m,⟨l,a,b⟩,next⟩ := run
    rw [p.give] at a
    rw [p.take] at b
    have eq := sep _ _ (overlap (start.symm.trans a))
    subst i
    obtain ⟨j,path⟩ := ih next b
    have first : Network.Walk p.graph (G.src e,p.send e) (u,p.recv e) 1 :=
      .snoc .nil ((p.step).mpr ⟨e,used,rfl,rfl⟩)
    exact ⟨j,by simpa only [List.length_cons,Nat.one_add] using first.append path⟩

theorem positive_iff (sep : p.Separate D) (n : Nat) :
    (∃ v z es s t, es.length = n+1 ∧ LongPath.Route G v es z ∧ Path D G.give G.take es s t) ↔
    ∃ a b, Network.Walk p.graph a b (n+1) := by
  constructor
  · rintro ⟨v,z,_|⟨e,es⟩,s,t,size,walk,run⟩
    · contradiction
    obtain ⟨_,⟨w,first,_⟩,_⟩ := id run
    rw [p.give] at first
    obtain ⟨j,h⟩ := read sep walk run first
    rw [size] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨es,size,walk,run⟩ := p.path D h
    exact ⟨_,_,_,_,_,size,walk,run⟩

/-- Count vertices, including the final vertex. A cover can have repeats. -/
private theorem bound {Y : Type} {d : Y → List Y} {x y : Y} {k : Nat}
    (ac : Acyclic d) (h : Network.Walk d x y k)
    (ys : List Y) (all : ∀ z, z = y ∨ Before d z y → z ∈ ys) :
    k < ys.length := by
  classical
  induction h generalizing ys with
  | nil => exact List.length_pos_of_mem (all _ (.inl rfl))
  | @snoc u v k _ uv ih =>
    have edge : Before d u v := ⟨0,.snoc .nil uv⟩
    have old (z) (hz : z = u ∨ Before d z u) : z ∈ ys.erase v := by
      have step : Before d z v := hz.elim (fun e => e.symm ▸ edge) (fun h => h.trans edge)
      have ne : z ≠ v := by rintro rfl; exact ac _ step
      exact (List.mem_erase_of_ne ne).mpr (all _ (.inr step))
    have lt := ih _ old
    rw [List.length_erase_of_mem (all _ (.inl rfl))] at lt
    omega

theorem cutoff (sep : p.Separate D) (vs : List V) (cs : List C)
    (vertices : ∀ v, v ∈ vs) (colors : ∀ i, i ∈ cs) (ac : Acyclic p.graph)
    {v z : V} {es : List E} {s t : List X}
    (walk : LongPath.Route G v es z) (run : Path D G.give G.take es s t)
    (ne : es ≠ []) : es.length < vs.length * cs.length := by
  cases es with
  | nil => contradiction
  | cons e es =>
    obtain ⟨a,b,w⟩ := (positive_iff sep es.length).mp ⟨_,_,_,_,_,rfl,walk,run⟩
    have cover : ∀ z : V × C, z ∈ vs.flatMap (fun x => cs.map (Prod.mk x)) := by
      rintro ⟨x,i⟩
      exact List.mem_flatMap.mpr ⟨x,vertices _,List.mem_map.mpr ⟨i,colors _,rfl⟩⟩
    have lt := bound ac w _ (fun z _ => cover z)
    have len (xs : List V) : (xs.flatMap (fun x => cs.map (Prod.mk x))).length =
        xs.length * cs.length := by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
    rwa [len] at lt

theorem long_iff (sep : p.Separate D) (fin : FiniteGraph V) (colors : FiniteGraph C) :
    Long D G ↔ ¬ Acyclic p.graph := by
  refine ⟨fun long ac => ?_,p.long_of_cycle D⟩
  obtain ⟨vs,_,hv⟩ := fin
  obtain ⟨cs,_,hc⟩ := colors
  obtain ⟨v,z,es,s,t,len,walk,run⟩ := long (vs.length * cs.length + 1)
  have lt := cutoff sep vs cs hv hc ac walk run (by rintro rfl; simp at len)
  omega

end Codes
end TLCA12.Offset.Palette
