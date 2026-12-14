import TLCA12.LiftSiteGraph

/-! On compatible junctions every route projects to a walk on sites.
A prefix schedule gives the converse, with no compatibility condition. -/
namespace TLCA12.Offset.LiftSite.Mark
open Scheme Palette Return Network LongPath

variable {V E X C : Type} {D : Alphabet X} {G : Diagram V E X}
  {m : Mark G C} [DecidableEq C] [DecidableEq X]

omit [DecidableEq C] in
theorem junctions (ok : m.Matches D) : m.Junctions D := by
  intro e f _ h
  apply ok [e,f] _ _ _ _ _ _ h
  · exact List.mem_flatMap.mpr ⟨e,by simp,by simp⟩
  · exact List.mem_flatMap.mpr ⟨f,by simp,by simp⟩

theorem project (ok : m.Junctions D) {a b : V} {e : E} {es : List E} {s t : List X}
    (walk : LongPath.Route G a (e :: es) b) (run : Path D G.give G.take (e :: es) s t) :
    ∃ d, Walk m.sites.d (a,m.send e) (b,d) (es.length + 1) := by
  induction es generalizing a e s with
  | nil =>
    cases walk with
    | cons mem tail =>
      cases tail
      exact ⟨m.recv e,.snoc .nil ((m.code.step).mpr ⟨e,mem,rfl,rfl⟩)⟩
  | cons f es ih =>
    cases walk with
    | @cons u _ _ _ used rest =>
      obtain ⟨y,⟨w,_,take⟩,tail⟩ := run
      obtain ⟨_,⟨z,give,_⟩,_⟩ := id tail
      have j : u = G.src f := by cases rest; rfl
      have eq := ok e f (j ▸ used) (overlap (take.symm.trans give))
      have edge : Walk m.sites.d (G.src e,m.send e) (u,m.send f) 1 :=
        .snoc .nil ((m.code.step).mpr ⟨e,used,eq,rfl⟩)
      obtain ⟨d,h⟩ := ih rest tail
      exact ⟨d,by simpa [Nat.one_add] using edge.append h⟩

theorem positive_iff (ok : m.Junctions D) (plan : Schedulable D m.sites) (n : Nat) :
    (∃ v z es s t, es.length = n+1 ∧ LongPath.Route G v es z ∧ Path D G.give G.take es s t) ↔
    ∃ a b, Walk m.sites.d a b (n+1) := by
  constructor
  · rintro ⟨v,z,_|⟨e,es⟩,s,t,len,walk,run⟩
    · contradiction
    obtain ⟨d,h⟩ := project ok walk run
    exact ⟨_,_,by simpa [← len] using h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨s,hs⟩ := plan
    obtain ⟨es,p,len,walk,run⟩ := path hs h []
    exact ⟨_,_,_,_,_,len,walk,run⟩

theorem long_iff (fin : FiniteGraph V) (colors : FiniteGraph C)
    (ok : m.Junctions D) (plan : Schedulable D m.sites) :
    Long D G ↔ ¬ Acyclic m.sites.d := by
  refine ⟨fun many => ?_,unbounded plan⟩
  have transfer : Long (letters C) m.simple := by
    intro n
    obtain ⟨a,b,w⟩ := (positive_iff ok plan n).mp (many (n+1))
    cases w with
    | snoc h _ =>
      obtain ⟨_,len,walk,run⟩ := m.code.path (letters C) h
      exact ⟨_,_,_,_,_,len,walk,run⟩
  exact (m.code.long_iff m.separate fin colors).mp transfer

end TLCA12.Offset.LiftSite.Mark
