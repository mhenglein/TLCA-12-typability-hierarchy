import TLCA12.CrossTestProgram

/-! The forward language gives the argument type. The backward
language gives its expected domain. At inactive forward entries use I. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape.Probe
variable [DecidableEq E] {S : Action D 0 K} {T : Data E K}

def funTy (Z : Con K .star) := Con.arr Z (Fan.name K)

def supply (G : Diagram V E X) (T : Data E K) (e : E) (h : List E) :=
  if live G (G.src e) h then T.d e h else Fan.name K

def input (G : Diagram V E X) (p q : List E) (T : Data E K) (e : E) :=
  Cyclic.tripleTy (rowTy (fun h => funTy (T.b e h)) (tails p))
    (rowTy (supply G T e) (tails q))

def output (G : Diagram V E X) (p q : List E) (T : Data E K) (v : V) :=
  Cyclic.tripleTy (rowTy (fun h => funTy (T.a h)) (tails p))
    (rowTy (out G T.c v) (tails q))

def ctx (G : Diagram V E X) (p q : List E) (T : Data E K) (v : V) :=
  (G.slots v).map (input G p q T)

omit [DecidableEq E] in
theorem funFit (g : Aligned G p q S T) (e : E) (h : List E) :
    (funTy (T.b e h)).Fits 0 := ⟨g.fitB e h,Fan.good _ _⟩

theorem argFit (g : Aligned G p q S T) (e : E) (h : List E) :
    (supply G T e h).Fits 0 := by
  unfold supply
  split
  · exact g.fitD _ _
  · exact Fan.good _ _

theorem inputFit (g : Aligned G p q S T) (e : E) :
    (input G p q T e).Fits 0 :=
  Cyclic.prodFits (rowFits (funFit g e) _) (rowFits (argFit g e) _)

theorem getPort (g : Aligned G p q S T) (mem : e ∈ G.slots v) :
    Ranked 0 (ctx G p q T v) (.var ((G.slots v).idxOf e)) (input G p q T e) :=
  .var (by simp [ctx,position mem]) (inputFit g _)

theorem link (g : Aligned G p q S T) (e : E) :
    S.run (G.take e) (input G p q T e) = S.run (G.give e) (output G p q T (G.src e)) := by
  rw [← S.seq_eq,← S.seq_eq,input,output,Cyclic.prodSub,Cyclic.prodSub,
    rowSub,rowSub,rowSub,rowSub]
  congr 1
  · apply agree
    intro h hp
    have eq := g.wireA h hp e
    rw [← S.seq_eq,← S.seq_eq] at eq
    rw [funTy,funTy,Con.sub,Con.sub,eq]
    rfl
  · apply agree
    intro h hq
    simp only [supply,out]
    split
    · rw [S.seq_eq,S.seq_eq,g.wireC h hq e]
    · rfl

end TLCA12.Offset.CrossTest
