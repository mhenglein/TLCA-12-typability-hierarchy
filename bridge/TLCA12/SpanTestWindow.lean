import TLCA12.SpanTestPower

/-! Observe delayed terms inside any sufficiently large window of substitutions. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

structure Pair (X : Type) where
  s : Action X
  t : Action X
  comm : Comm s t
  xs : List X
  fin : ∀ x, x ∈ xs
  left : ∀ x, Closed 0 (s x)
  right : ∀ x, Closed 0 (t x)

def Pair.rev (w : Pair X) : Pair X :=
  ⟨w.t,w.s,w.comm.symm,w.xs,w.fin,w.right,w.left⟩

def view (w : Pair X) (i j : Int) (A : Tree X) :=
  run w.t j.toNat (run w.s i.toNat A)

def Loc (w : Pair X) (A : Tree X) (k : Int) (p : Path) (B : Tree X) :=
  ∃ n : Int, ∀ i j : Int, n ≤ i → n ≤ j →
    At (view w i j A) p (view w (i-k) (j+k) B)

abbrev Same (w : Pair X) (A : Tree X) (k : Int) (B : Tree X) := Loc w A k [] B

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int}

theorem view.grow (w : Pair X) (A : Tree X) {i j : Int} (a : 0 ≤ i) (b : 0 ≤ j)
    (m n : Nat) :
    view w (i+m) (j+n) A = run w.t n (run w.s m (view w i j A)) := by
  unfold view
  rw [show (i+m).toNat = i.toNat + m by omega,show (j+n).toNat = j.toNat + n by omega,
    run.add,run.add,w.comm.run m]

theorem view.rev (w : Pair X) (A : Tree X) (i j : Int) :
    view w.rev i j A = view w j i A := w.comm.symm.run _ _ _

theorem Loc.make {i j : Int} (a : 0 ≤ i) (b : 0 ≤ j) (c : 0 ≤ i-k) (d : 0 ≤ j+k)
    (h : At (view w i j A) p (view w (i-k) (j+k) B)) : Loc w A k p B := by
  refine ⟨i+j,fun u v f g => ?_⟩
  let m := (u-i).toNat
  let n := (v-j).toNat
  have z := (h.runBoth w.s m).runBoth w.t n
  rw [← view.grow w A a b,← view.grow w B c d,
    show i+m = u by dsimp [m]; omega, show j+n = v by dsimp [n]; omega,
    show i-k+m = u-k by dsimp [m]; omega, show j+k+n = v+k by dsimp [n]; omega] at z
  exact z

theorem Loc.flip (h : Loc w A k p B) : Loc w.rev A (-k) p B := by
  obtain ⟨n,f⟩ := h
  refine ⟨n,fun i j a b => ?_⟩
  rw [view.rev,view.rev,show j+-k = j-k by omega,show i- -k = i+k by omega]
  exact f j i b a

theorem At.loc (w : Pair X) (e : At A p B) : Loc w A 0 p B := by
  refine ⟨0,fun i j _ _ => ?_⟩
  rw [Int.sub_zero,Int.add_zero]
  exact (e.runBoth w.s _).runBoth w.t _

end TLCA12.Offset.SpanTest.Tree
