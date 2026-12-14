import TLCA12.WalkTestUnbranched

/-! A two-input obstruction independent of the rest of the graph.
Even the two suppliers and their client may be the same vertex. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold Network

def freeLetters (E : Type) : Alphabet E :=
  ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩

def color (G : Diagram V E X) (b : E → Bool) : Diagram V E Bool :=
  ⟨G.slots,G.src,fun _ => [],fun e => [b e]⟩

theorem colorFull (G : Diagram V E X) (b : E → Bool) : Full (freeLetters Bool) (color G b) := by
  intro p u v route
  suffices anyStart : ∀ s, ∃ t, Path (freeLetters Bool) (color G b).give (color G b).take p s t
    from ⟨[],anyStart []⟩
  clear route u v
  induction p with
  | nil => exact fun s => ⟨s,.refl _⟩
  | cons e p ih =>
    intro s
    obtain ⟨t,h⟩ := ih (b e::s)
    exact ⟨t,b e::s,⟨s,.refl _,.refl _⟩,h⟩

variable [DecidableEq V] {q : V} {i j : Nat}

def attack (i j : Nat) := Tm.ap (Cyclic.left (.var i)) (Cyclic.left (.var j))

def fork (v : V) (i j : Nat) (u : V) :=
  Cyclic.triple Fan.delta unit (if u = v then attack i j else unit)

theorem forkNormal (v : V) (i j : Nat) (u : V) : (fork v i j u).Normal := by
  apply Cyclic.tripleNormal (by simp [Fan.delta,Tm.Normal]) (by trivial)
  split
  · simp [attack,Cyclic.left,Tm.Normal]
  · trivial

private def bottom : Nat → Tm := fun _ => .var 0

omit [DecidableEq V] in
private theorem fill {Γ : OCtx K} {T : Con K .star} {x : Tm} (h : Ranked r Γ x T) :
    Ranked r [bot K] (x.sub bottom) T :=
  h.cut _ (fun _ U _ fit => .inst U (.var rfl botFits) fit)

private theorem see (v : V) (i j : Nat) (u : V) :
    Steps (Cyclic.left ((fork v i j u).sub bottom)) Fan.delta := by
  rw [fork,Cyclic.tripleCut]
  exact Cyclic.leftSteps ..

theorem forkReject {d : V → List V} {u w : V}
    (hi : (d v)[i]? = some u) (hj : (d v)[j]? = some w) (ne : i ≠ j) :
    ¬ Unbounded d (fun a => some (fork v i j a)) := by
  rintro ⟨K,A,sol⟩
  obtain ⟨r,h⟩ := (sol v _ rfl).finite_order
  obtain ⟨s,a⟩ := (sol u _ rfl).finite_order
  obtain ⟨t,b⟩ := (sol w _ rfl).finite_order
  let n := max r (max s t)
  let σ (k : Nat) := if k = i then (fork v i j u).sub bottom
    else if k = j then (fork v i j w).sub bottom else .var 0
  have main : Ranked n [bot K] ((fork v i j v).sub σ) (A v) := by
    apply (h.mono (show r ≤ n by unfold n; omega)).cut
    intro k U look fit
    unfold σ
    split
    · rename_i eq
      subst k
      simp only [List.getElem?_map,hi,Option.map_some,Option.some.injEq] at look
      exact look ▸ fill (a.mono (by unfold n; omega))
    split
    · rename_i eq
      subst k
      simp only [List.getElem?_map,hj,Option.map_some,Option.some.injEq] at look
      exact look ▸ fill (b.mono (by unfold n; omega))
    · exact .inst U (.var rfl botFits) fit
  rw [fork,Cyclic.tripleCut,ite_eq_left rfl] at main
  obtain ⟨L,Γ,T,z⟩ := Cyclic.lastField main
  have goal : Steps ((attack i j).sub σ) (.ap Fan.delta Fan.delta) := by
    change Steps (.ap (Cyclic.left (σ i)) (Cyclic.left (σ j))) _
    simp only [σ,ite_true,ite_eq_right (Ne.symm ne)]
    exact .ap (see ..) (see ..)
  exact Fan.noLoop (Ranked.unrename (fun _ => Γ.length) (goal.ranked z) (by simp))

end TLCA12.Offset.WalkTest
