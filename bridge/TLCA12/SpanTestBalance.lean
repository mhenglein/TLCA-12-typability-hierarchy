import TLCA12.SpanTestLocation

/-! Compare the powers needed on the two sides. This property is hereditary under delayed containment. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int}

def Bias (w : Pair X) (A : Tree X) :=
  ∃ a b : Nat, a ≤ b ∧ 0 < b ∧ ∃ n : Int, ∀ i j : Int, n ≤ i → n ≤ j →
    run w.s a (view w i j A) = run w.t b (view w i j A)

theorem Bias.make {a b : Nat} {i j : Int} (ab : a ≤ b) (pos : 0 < b)
    (u : 0 ≤ i) (v : 0 ≤ j)
    (e : run w.s a (view w i j A) = run w.t b (view w i j A)) : Bias w A := by
  refine ⟨a,b,ab,pos,i+j,fun k l hk hl => ?_⟩
  let m := (k-i).toNat
  let n := (l-j).toNat
  have h := (afterLeft w.comm.symm (afterLeft w.comm e m).symm n).symm
  rw [← view.grow w A u v,show i+m = k by dsimp [m]; omega,
    show j+n = l by dsimp [n]; omega] at h
  exact h

theorem Bias.pass (h : Bias w A) (e : Loc w A k p B) : Bias w B := by
  obtain ⟨a,b,r,z,m,u⟩ := h
  obtain ⟨n,v⟩ := e
  refine ⟨a,b,r,z,max (max m n + k) (max m n - k),fun i j hi hj => ?_⟩
  have g := inheritEq (v (i+k) (j-k) (by omega) (by omega)) (u _ _ (by omega) (by omega))
  rw [show i+k-k = i by omega,show j-k+k = j by omega] at g
  exact g

theorem view.left (w : Pair X) (A : Tree X) {i j : Int} (h : 0 ≤ i) (d : Nat) :
    view w (i+d) j A = run w.s d (view w i j A) := by
  unfold view
  rw [show (i+d).toNat = i.toNat+d by omega,run.add,w.comm.run d]

theorem view.right (w : Pair X) (A : Tree X) {i j : Int} (h : 0 ≤ j) (d : Nat) :
    view w i (j+d) A = run w.t d (view w i j A) := by
  unfold view
  rw [show (j+d).toNat = j.toNat+d by omega,run.add]

theorem Loc.turn (h : Loc w A k p A) (z : 0 < k) :
    ∃ d : Nat, 0 < d ∧ ∃ n : Int, 0 ≤ n ∧ ∀ j : Int, n ≤ j →
      At (run w.s d (view w j j A)) p (run w.t d (view w j j A)) := by
  obtain ⟨n,f⟩ := h
  refine ⟨k.toNat,by omega,max n 0,by omega,fun j a => ?_⟩
  have h := f (j+k.toNat) j (by omega) (by omega)
  rw [show j+k.toNat-k = j by omega, show j+k = j+k.toNat by omega,
    view.left w A (by omega),view.right w A (by omega)] at h
  exact h

end TLCA12.Offset.SpanTest.Tree
