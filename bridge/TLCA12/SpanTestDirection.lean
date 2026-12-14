import TLCA12.SpanTestBalance

/-! A proper cycle has exactly one possible direction. A period forces both weak inequalities. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int}

theorem times (c : Comm w.s w.t) {a b : Nat} (h : run w.s a A = run w.t b A)
    (d : Nat) : run w.s (a*d) A = run w.t (b*d) A := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [Nat.mul_succ,Nat.mul_succ,run.add,run.add,ih,← c.run,h,
      ← run.add,Nat.add_comm b,run.add]

theorem strictGrowth {s t : Action X} (c : Comm s t)
    (h : At (act s A) p (act t A)) (f : p ≠ []) {n : Nat} (z : 0 < n) :
    (run t n A).nodes < (run s n A).nodes := by
  have g := descend c h 0 n
  rw [Nat.zero_add] at g
  apply g.strict
  intro b
  have u := copies.long f n
  rw [b,List.length_nil] at u
  omega

theorem Loc.forward (h : Loc w A k p A) (z : 0 < k) (f : p ≠ []) : Bias w A := by
  obtain ⟨d,hd,n,hn,g⟩ := h.turn z
  have a : At (act (pow w.s d) (view w n n A)) p (act (pow w.t d) (view w n n A)) := by
    rw [← run.eq_act,← run.eq_act]
    exact g n (Int.le_refl _)
  obtain ⟨l,r,m,lt,b⟩ := unequal w.xs w.fin (w.comm.pow d d) a f
  rw [run.mul,run.mul,run.mul,← view.right w A hn] at b
  exact Bias.make (Nat.mul_le_mul_left d (Nat.le_of_lt lt))
    (Nat.mul_pos hd (by omega)) hn (by omega) b

theorem Loc.noReverse (h : Loc w A k p A) (z : 0 < k) (f : p ≠ []) : ¬ Bias w.rev A := by
  obtain ⟨d,_,n,_,g⟩ := h.turn z
  rintro ⟨a,b,lt,u,m,v⟩
  let j := max n m
  have a1 := v j j (by dsimp [j]; omega) (by dsimp [j]; omega)
  rw [view.rev] at a1
  have a2 := times (w := w) w.comm a1.symm d
  have a3 := g j (by dsimp [j]; omega)
  rw [run.eq_act,run.eq_act] at a3
  have a4 := strictGrowth (w.comm.pow d d) a3 f u
  rw [run.mul,run.mul,Nat.mul_comm d b,a2] at a4
  exact (Nat.not_lt_of_ge (run.mono _ (Nat.mul_le_mul_right d lt) _)) a4

end TLCA12.Offset.SpanTest.Tree
