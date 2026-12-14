import TLCA12.PairShapeProbeReject

/-! Type the same program at each site. Only the first field of
an input is a parameter. The remaining input fields have closed types. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

def dupTy (K : List Kind) := Con.arr (Fan.name K) (Fan.name K)

def pool (K : List Kind) (n : Nat) := List.replicate n (Fan.name K)

def input (G : Diagram V E X) (P : E → Con K .star) (e : E) :=
  Cyclic.tripleTy (P e) (packTy (pool K (G.slots (G.src e)).length))

def output (G : Diagram V E X) (P : E → Con K .star) (v : V) :=
  Cyclic.tripleTy (dupTy K) (packTy ((G.slots v).map P))

private theorem poolFit {n : Nat} : ∀ T ∈ pool K n, T.Fits 0 := by
  intro T h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact Fan.good _ _

variable {P : E → Con K .star}

theorem inputFit (G : Diagram V E X) (ok : ∀ e, (P e).Fits 0) (e : E) :
    (input G P e).Fits 0 := Cyclic.prodFits (ok e) (pack_fits poolFit)

private theorem slot (ok : ∀ e, (P e).Fits 0) (pos : (G.slots v)[i]? = some e) :
    Ranked 0 ((G.slots v).map (input G P)) (.var i) (input G P e) :=
  .var (by simp [pos]) (inputFit G ok _)

private theorem readType (ok : ∀ e, (P e).Fits 0) {z : Nat × Nat}
    (pos : z ∈ pairs G.d v) :
    Ranked 0 ((G.slots v).map (input G P)) (read z) (Fan.name K) := by
  obtain ⟨f,hf,lt⟩ := positions.mp pos
  exact project_typed poolFit (by simp [pool,lt])
    (Cyclic.rightType (ok f) (pack_fits poolFit) (slot ok hf))

private theorem checkType (ok : ∀ e, (P e).Fits 0) (zs : List (Nat × Nat))
    (sub : ∀ z ∈ zs, z ∈ pairs G.d v) :
    Ranked 0 ((G.slots v).map (input G P)) (check zs) (Fan.name K) := by
  induction zs with
  | nil => exact unit_typed
  | cons z zs ih =>
    have term := readType ok (sub z List.mem_cons_self)
    have self : Ranked 0 ((G.slots v).map (input G P)) (.ap (read z) (read z)) (Fan.name K) :=
      .ap (.inst (Fan.name K) term (Fan.good _ _)) term
    exact .ap (.inst (Fan.name K) self (Fan.good _ _))
      (ih (fun w h => sub w (List.mem_cons_of_mem _ h)))

theorem typing (G : Diagram V E X) (ok : ∀ e, (P e).Fits 0) (v : V) :
    Ranked 0 ((G.slots v).map (input G P)) (program G.d v) (output G P v) := by
  apply Cyclic.tripleType _ _ (checkType ok _ (fun _ h => h))
  · exact (Fan.duplicate K 0).rename Nat.succ (by simp)
  · have fit : ∀ T ∈ (G.slots v).map P, T.Fits 0 := by
      intro T h
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
      exact ok e
    have build := pack_typed fit
    simp only [List.length_map] at build
    simp only [seeds,Diagram.d,List.length_map]
    apply build.cut
    intro k T look _
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ look)
    exact Cyclic.leftType (ok e) (pack_fits poolFit) (slot ok he)

end TLCA12.Offset.PairShape.Probe
