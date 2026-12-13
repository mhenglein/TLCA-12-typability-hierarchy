import TLCA12.WalkNormalRecover
import TLCA12.WalkNormalTuple

/-! Direct tuples of the projected definitions. No let binders
or applications of an abstraction are inserted. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Network Scheme Return

variable {X E V : Type} {G : Diagram V E X} {p : Layout G}
  (c : Selection p.expand) [DecidableEq p.Cell] [DecidablePred c.c.live]
  {r : Nat} {D : Alphabet X} {b : Tm} {s t : List X} {es : List p.Pin}

def program (b : Tm) (v : V) : Tm :=
  tuple (List.ofFn (fun j => component c b ⟨v,j⟩))

theorem program_normal (hb : b.Normal) (v : V) : (program c b v).Normal := by
  apply tuple_normal
  intro t ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
  exact normal c hb _

theorem forward (ok : EndAt r (.lam b)) :
    AtOrder r G.d (fun v => some (program c b v)) := by
  obtain ⟨K,T,h⟩ := ok
  refine ⟨K,outer c T,fun v => ⟨pack_fits (block c h.fits.1 v),?_⟩⟩
  intro t eq
  cases eq
  apply tuple_intro
  exact fields (fun j => upper c h ⟨v,j⟩)

theorem backward (lap : c.Lap es) (move : Path D p.expand.give p.expand.take es s t)
    (clean : plug b (.var 0) = b) (h : At D r G (fun v => some (program c b v))) :
    Arrow D r s t (.lam b) := by
  obtain ⟨K,S,A,B,solution⟩ := h
  apply Exists.elim (extract (c := c) solution clean ?_)
  · exact fun _ route => route.arrow lap move
  · intro v
    obtain ⟨ps,terms,prod⟩ := tuple_split (solution.term v _ rfl)
    obtain ⟨F,rfl,parts⟩ := unpack terms
    refine ⟨F,parts,?_⟩
    simpa only [List.length_ofFn] using prod

end TLCA12.Offset.Fold.Walk
