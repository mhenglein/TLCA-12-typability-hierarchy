import TLCA12.FacesBackward
import TLCA12.FacesGlue
import TLCA12.FacesRead

/-! One generic typing of the original terms. Its finitely many
faces realize all tests in Peng's observation semantics. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Network Palette Scheme

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X} {p : V → Option Tm}
  {l : Codes G C} {r : Nat} [DecidableEq C]

theorem observe (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ac : Acyclic l.graph) (h : At D r G p) : Observed l p := by
  classical
  obtain ⟨K,S,A,B,typed⟩ := h
  obtain ⟨ρ,he,⟨s⟩,⟨a⟩⟩ := interpret l typed
  have finite := finiteProd fin colors
  obtain ⟨x,hp,pos⟩ := a.positive s finite ac he
  obtain ⟨vs,_,every⟩ := fin
  obtain ⟨es,_,all⟩ := ports
  obtain ⟨t,ht,tests⟩ := a.negative s vs es all finite ac he hp pos
  obtain ⟨cs,_,cover⟩ := colors
  obtain ⟨σ,i,o,δ,env,inputs,outputs,pick⟩ := glue cs cover A B ρ x t he hp ht
  have giving (c v) : (s.output σ i o v).act (δ c) = s.output (ρ c) (x c) (t c) v :=
    s.output_act env inputs outputs (δ c) (pick c).1 (pick c).2.1 (pick c).2.2 v
  have taking (c e) : (s.input vs σ i o e).act (δ c) = s.input vs (ρ c) (x c) (t c) e :=
    s.input_act vs env inputs outputs (δ c) (pick c).1 (pick c).2.1 (pick c).2.2 e
  refine ⟨s.output σ i o,s.input vs σ i o,δ,s.good vs every env inputs outputs,?_⟩
  intro e
  rw [giving,taking]
  exact tests e

theorem extract (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ac : Acyclic l.graph) (h : At D r G p) : Templates l p :=
  read fin ports (observe fin ports colors ac h)

end TLCA12.Offset.Faces
