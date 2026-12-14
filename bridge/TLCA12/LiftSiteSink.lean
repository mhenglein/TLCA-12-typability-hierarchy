import TLCA12.LiftSiteLet
import TLCA12.AdapterNetwork
import TLCA12.OffsetCriterion

/-! A fresh terminal vertex with a single fresh, unshifted input.
The supplier and its other comparisons need not be acyclic. -/
namespace TLCA12.Offset.LiftSite.Sink
open FomegaCollapse Scheme

variable {V E X : Type} {K : List Kind} {i : Nat} {D : Alphabet X}
  {G : Diagram V E X} {u : V} {p : Option V → Option Tm}

def extend (G : Diagram V E X) (u : V) : Diagram (Option V) (Option E) X where
  slots
    | none => [none]
    | some v => (G.slots v).map some
  src e := some (e.elim u G.src)
  give e := e.elim [] G.give
  take e := e.elim [] G.take

def consumer (p : Option V → Option Tm) := (p none).getD (.var 0)

theorem forget (h : At D i (extend G u) p) : At D i G (fun v => p (some v)) := by
  obtain ⟨K,S,A,B,f⟩ := h
  refine ⟨K,S,fun v => A (some v),fun e => B (some e),fun _ => f.out _,
    fun _ => f.input _,?_,fun e => f.edge (some e)⟩
  intro v t eq
  simpa only [extend,List.map_map,Function.comp_def] using f.term (some v) t eq

theorem external {q : V → Option Tm} (h : At D i G q) :
    At D i (extend G u) (fun v => v.elim none q) := by
  obtain ⟨K,S,A,B,f⟩ := h
  refine ⟨K,S,fun v => v.elim (A u) A,fun e => e.elim (A u) B,?_,?_,?_,?_⟩
  · rintro (_|v)
    · exact f.out u
    · exact f.out v
  · rintro (_|e)
    · exact f.out u
    · exact f.input e
  · rintro (_|v) t eq
    · contradiction
    · simpa [extend,Function.comp_def] using f.term v t eq
  · rintro (_|e)
    · exact .var rfl (f.out u)
    · exact f.edge e

variable [DecidableEq V]

def contract (G : Diagram V E X) (u : V) (p : Option V → Option Tm) (v : V) :=
  if v = u then (p (some v)).map (fun m => attach (G.slots v).length m (consumer p))
  else p (some v)

theorem pack (h : At D i (extend G u) p) :
    At D i G (contract G u p) ∧ Ordinary i 1 (consumer p) := by
  obtain ⟨K,S,A,B,f⟩ := h
  have body : ∃ Q, Ranked i [A (some u)] (consumer p) Q := by
    unfold consumer
    cases eq : p none with
    | none => exact ⟨_,.var rfl (f.out (some u))⟩
    | some n => exact ⟨_,changeInput (f.edge none) (f.term none n eq)⟩
  obtain ⟨Q,g⟩ := body
  refine ⟨⟨K,S,fun v => A (some v),fun e => B (some e),fun _ => f.out _,
    fun _ => f.input _,?_,fun e => f.edge (some e)⟩,K,_,_,rfl,g⟩
  intro v t eq
  have term (m) (h : p (some v) = some m) :
      Ranked i ((G.slots v).map fun e => B (some e)) m (A (some v)) := by
    simpa only [extend,List.map_map,Function.comp_def] using f.term (some v) m h
  unfold contract at eq
  split at eq
  next same =>
    subst v
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp eq
    have t := (attach_iff (n := consumer p)).mpr
      ⟨_,_,term m hm,g,Ranked.var rfl (f.out (some u))⟩
    simpa only [List.length_map] using t
  next => exact term t eq

end TLCA12.Offset.LiftSite.Sink
