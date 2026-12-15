import TLCA12.DecisionTest

/-! Compile a pattern list to an explicit finite graph, with one
vertex per distinct subexpression. Duplicate entries are permitted. -/
namespace TLCA12.Offset.Pattern
open Decision
deriving instance DecidableEq for Form

namespace Pairs
variable {X : Type} {ps : Pairs X}

def parts (ps : Pairs X) : ps.Vertex → List (ps.Vertex × ps.Vertex × ps.Vertex)
  | ⟨.hole _,_⟩ => []
  | ⟨.arr a b,h⟩ => [(⟨_,h⟩,⟨a,(children h).1⟩,⟨b,(children h).2⟩)]

theorem inParts (x y a b : ps.Vertex) :
    (x,a,b) ∈ ps.parts y ↔ x = y ∧ y.val = Form.arr a.val b.val := by
  obtain ⟨y,h⟩ := y
  cases y with
  | hole => simp [parts]
  | arr c d =>
    simp only [parts,List.mem_singleton,Prod.mk.injEq,Form.arr.injEq]
    simp only [Subtype.ext_iff]
    exact and_congr_right fun _ => and_congr eq_comm eq_comm

variable [DecidableEq X]

def input (ps : Pairs X) : Input ps.Vertex :=
  ⟨ps.nodes.attach.eraseDups,ps.nodes.attach.flatMap ps.parts,
    ps.attach.map fun p => (⟨p.val.1,(roots p.property).1⟩,⟨p.val.2,(roots p.property).2⟩)⟩

theorem full (ps : Pairs X) : ps.input.Full :=
  fun v => List.mem_eraseDups.mpr (List.mem_attach ps.nodes v)

theorem input_graph (ps : Pairs X) : ps.input.graph = ps.graph := by
  have f (x a b : ps.Vertex) : ps.input.graph.fork x a b ↔ ps.graph.fork x a b := by
    change (x,a,b) ∈ ps.nodes.attach.flatMap ps.parts ↔ x.val = Form.arr a.val b.val
    simp [inParts]
  have g (x y : ps.Vertex) : ps.input.graph.ask x y ↔ ps.graph.ask x y := by
    change (x,y) ∈ ps.input.requests ↔ (x.val,y.val) ∈ ps
    constructor
    · intro z
      obtain ⟨⟨⟨a,b⟩,h⟩,_,e⟩ := List.mem_map.mp z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact h
    · intro z
      exact List.mem_map.mpr ⟨⟨_,z⟩,List.mem_attach _ _,rfl⟩
  have u : ps.input.graph.fork = ps.graph.fork :=
    funext fun x => funext fun a => funext fun b => propext (f x a b)
  have w : ps.input.graph.ask = ps.graph.ask :=
    funext fun x => funext fun y => propext (g x y)
  exact (congrArg (fun e => Graph.mk e ps.input.graph.ask) u).trans
    (congrArg (Graph.mk ps.graph.fork) w)

def check (ps : Pairs X) (r : Nat) : Bool := ps.input.test r

theorem check_iff (ps : Pairs X) (r : Nat) :
    ps.check r = true ↔ ps.Solvable r := by
  rw [check,Input.correct (full ps),input_graph,equivalent]

theorem judgement (a b : Form X) (r : Nat) :
    check [(a,b)] r = true ↔ Test a b r := (check_iff _ _).trans test.symm

end Pairs
end TLCA12.Offset.Pattern
