import TLCA12.PairShapeMinimum
import TLCA12.WalkNormalSyntax
import TLCA12.WalkNormalPair

/-! Return the self-application abstraction, the first fields of every
predecessor, and one self-application for each possible two-step path.
The program reads only the incidence graph. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

def pairs (d : V → List V) (v : V) : List (Nat × Nat) :=
  (d v).zipIdx.flatMap fun z => (List.range (d z.1).length).map (Prod.mk z.2)

def read (z : Nat × Nat) := project z.2 (Cyclic.right (.var z.1))

def check : List (Nat × Nat) → Tm
  | [] => unit
  | z::zs => .ap (.ap (read z) (read z)) (check zs)

def seeds (n : Nat) := (pack n).sub (fun i => Cyclic.left (.var i))

def program (d : V → List V) (v : V) :=
  Cyclic.triple Fan.delta (seeds (d v).length) (check (pairs d v))

def labels (d : V → List V) (v : V) := some (program d v)

theorem positions : (i,j) ∈ pairs G.d v ↔
    ∃ f, (G.slots v)[i]? = some f ∧ j < (G.slots (G.src f)).length := by
  simp only [pairs,List.mem_flatMap,List.mem_map,List.mem_range,
    List.mem_zipIdx_iff_getElem?,Diagram.d,List.getElem?_map,List.length_map,
    Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,k⟩,⟨f,h,rfl⟩,l,h',rfl,rfl⟩
    exact ⟨f,h,h'⟩
  · rintro ⟨f,h,h'⟩
    exact ⟨(G.src f,i),⟨f,h,rfl⟩,j,h',rfl,rfl⟩

private theorem packNormal (n : Nat) : (pack n).Normal := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fold.pack]
    apply pair_normal (x := .var 0) trivial
    rw [show (pack n).ren Nat.succ = (pack n).sub (fun i => .var (i+1)) by
      simpa only [Tm.sub_id,Tm.ren] using Walk.renameSub (pack n) Tm.var Nat.succ]
    exact Walk.replace _ _ ih (by intro i; exact ⟨trivial,by simp⟩)

private theorem checkNormal (zs : List (Nat × Nat)) : (check zs).Normal := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    have h : Walk.Neutral (read z) :=
      Walk.project_neutral _ _ ⟨by simp [Cyclic.right,Tm.Normal],by simp [Cyclic.right]⟩
    exact ⟨⟨h.1,h.1,h.2⟩,ih,by simp⟩

theorem normal (d : V → List V) (v : V) : (program d v).Normal := by
  apply Cyclic.tripleNormal _ _ (checkNormal _)
  · simp [Fan.delta,Tm.Normal]
  · apply Walk.replace _ _ (packNormal _)
    intro i
    exact ⟨by simp [Cyclic.left,Tm.Normal],by simp [Cyclic.left]⟩

end TLCA12.Offset.PairShape.Probe
