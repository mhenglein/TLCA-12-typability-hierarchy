import TLCA12.RayTestSelect

/-! Close a variable tail after a height-dependent number of arrows.
An instantiation can supply any additional missing arrows at a use. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

private theorem base : Bounded 0 [.star] := by
  intro k h
  obtain rfl : k = .star := by simpa using h
  exact Nat.le_refl _

private def replaceTail (n : Nat) : KSub [.star] [.star]
  | _,.top => spine n
  | _,.old z => nomatch z

private theorem fill (m n : Nat) : (spine m).sub (replaceTail n) = spine (m+n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [spine,Con.sub,ih,Nat.succ_add]
    rfl

theorem read {Γ : OCtx []} (look : Γ[i]? = some (Scheme.close (spine j))) (le : j ≤ n) :
    Ranked 0 (Γ.map (Con.ren (fromEmpty [.star]))) (.var i) (spine n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← fill]
  apply eliminate base (P := spine j)
  · exact .var (by simp [look]) ((close_fits base (fits j _)).ren _)
  · intro l z _
    cases z with
    | top => exact fits _ _
    | old y => cases y

variable [DecidableEq X] {R : V → E → Prop} {U : V → Prop} {m : V → Tm}

theorem Acts.ordinary (a : Acts G x R U m) (cap : ∀ e, (G.take e).count x ≤ n)
    (h : ∃ k, ∀ v, U v → ∀ e, R v e → Cost G x k v e) :
    AtOrder 0 G.d (fun v => some (m v)) := by
  classical
  obtain ⟨k,b⟩ := h
  let A v := if U v then Scheme.close (spine (k v + n)) else Fan.name []
  refine ⟨[],A,fun v => ⟨?_,?_⟩⟩
  · unfold A
    split
    · exact close_fits base (fits _ _)
    · exact Fan.good _ _
  · intro z he
    cases he
    by_cases hv : U v
    · obtain ⟨e,i,r,hu,slot,eq⟩ := (a v).1 hv
      rw [eq,show A v = _ from ite_eq_left hv]
      apply bindAll base
      have g := b _ hv _ r
      unfold Cost at g
      have l := cap e
      let j := k v + n - (G.take e).count x
      have look : ((G.d v).map A)[i]? = some (Scheme.close (spine (k (G.src e) + n))) := by
        simp [Diagram.d,A,slot,hu]
      have term := typed (k := j) (a := (G.give e).count x) ((G.take e).count x) 0
        (RayTest.read look (by unfold j; omega))
      rwa [show j+(G.take e).count x = k v+n by unfold j; omega] at term
    · rw [(a v).2 hv,show A v = _ from ite_eq_right hv]
      exact ident _ _

theorem Acts.iff (a : Acts G x R U m) (det : Single R) (cap : ∀ e, (G.take e).count x ≤ n) :
    Unbounded G.d (fun v => some (m v)) ↔
      ∃ k, ∀ v, U v → ∀ e, R v e → Cost G x k v e :=
  ⟨fun h => Classical.byContradiction fun no => a.reject det no h,
    fun b => (a.ordinary cap b).omega⟩

end TLCA12.Offset.RayTest
