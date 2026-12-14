import TLCA12.WalkTestFork

/-! Label a single port by Z → I and all others by Z. The first
receives Z := I and the others receive Z := I → I. All output types agree. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold PairShape.Probe

private abbrev L := [Kind.star]
private def Z := Con.var (KVar.top : KVar L .star)

private def pick (T : Con L .star) : KSub L L
  | _, .top => T
  | _, .old x => nomatch x

variable [DecidableEq E] {f : E} {i j : Nat}

private def tag (e a : E) : Con L .star :=
  if a = e then .arr Z (Fan.name L) else Z

private def image (b : Bool) : Con L .star :=
  if b then Fan.name L else dupTy L

private theorem tagFit (e a : E) : (tag e a).Fits 0 := by
  unfold tag
  split
  · exact ⟨Nat.zero_le _,Fan.good _ _⟩
  · exact Nat.zero_le _

omit [DecidableEq E] in
private theorem fits (b : Bool) : KSub.Fits 0 (pick (image b)) := by
  intro k x _
  cases x with
  | old y => cases y
  | top =>
    change (image b).Fits 0
    unfold image
    split
    · exact Fan.good _ _
    · exact (Fan.duplicate L 0).fits

private def mark : Action (freeLetters Bool) 0 L :=
  ⟨fun a => pick (image a),fits,fun _ _ no => False.elim (no trivial)⟩

private def inputTy (e a : E) := Cyclic.tripleTy (tag e a) (Fan.name L)

def isolate (e a : E) := decide (a = e)

private theorem hits (e a : E) :
    mark.run [isolate e a] (inputTy e a) = Cyclic.tripleTy (dupTy L) (Fan.name L) := by
  change (inputTy e a).sub (pick (image (isolate e a))) = _
  rw [inputTy,Cyclic.prodSub]
  by_cases h : a = e
  · subst a; simp [tag,image,isolate]; rfl
  · simp [tag,image,isolate,h]; rfl

variable [DecidableEq V]

theorem forkLiteral (hi : (G.slots v)[i]? = some e) (hj : (G.slots v)[j]? = some f)
    (ne : e ≠ f) : Dual.Literal (freeLetters Bool) r (color G (isolate e))
      (fun u => some (fork v i j u)) := by
  apply PairShape.Probe.larger _ (Nat.zero_le _)
  have inFit (a) := Cyclic.prodFits (tagFit e a) (Fan.good L 0)
  refine ⟨L,mark,fun _ => Cyclic.tripleTy (dupTy L) (Fan.name L),inputTy e,
    fun _ => Cyclic.prodFits (Fan.duplicate L 0).fits (Fan.good _ _),inFit,?_,hits e⟩
  intro u x hx
  cases hx
  apply Cyclic.tripleType ((Fan.duplicate L 0).rename Nat.succ (by simp)) unit_typed
  split
  · rename_i eq
    subst u
    have get {a k} (pos : (G.slots v)[k]? = some a) :
        Ranked 0 ((G.slots v).map (inputTy e)) (Cyclic.left (.var k)) (tag e a) :=
      Cyclic.leftType (tagFit e a) (Fan.good _ _) (.var (by simp [pos,inputTy]) (inFit _))
    have x := get hi
    have y := get hj
    rw [tag,ite_eq_left rfl] at x
    rw [tag,ite_eq_right ne.symm] at y
    exact .ap x y
  · exact unit_typed

omit [DecidableEq E] [DecidableEq V] in
theorem forkCounter (bad : ¬ Single G) :
    ∃ b, Cyclic.Counter (freeLetters Bool) (color G b) := by
  classical
  apply Classical.byContradiction
  intro no
  apply bad
  intro v e f he hf
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hf
  have diff : i ≠ j := by
    intro eq
    subst j
    exact ne (Option.some.inj (hi.symm.trans hj))
  apply no
  exact ⟨isolate e,fork v i j,forkNormal v i j,fun _ => forkLiteral hi hj ne,
    forkReject (v := v) (u := G.src e) (w := G.src f)
      (by simp [color,Diagram.d,hi]) (by simp [color,Diagram.d,hj]) diff⟩

end TLCA12.Offset.WalkTest
