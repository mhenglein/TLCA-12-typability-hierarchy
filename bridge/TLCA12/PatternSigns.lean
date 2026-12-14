import TLCA12.PatternGraph

/-! A nonzero period and a strict return cannot coexist. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}

theorem Safe.sameSign (s : G.Safe) (a : G.Down x i x) (b : G.Down x j x)
    (p : 0 < i) : 0 < j := by
  have z : j ≠ 0 := fun e => s x (e ▸ b)
  by_cases h : 0 < j
  · exact h
  have c := (a.times (-j).toNat (by omega)).add (b.times i.toNat (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j),
    Int.toNat_of_nonneg (by omega : 0 ≤ i),Int.mul_neg,Int.mul_comm j] at c
  exact (s x (by rwa [show -(i*j)+i*j = 0 by omega] at c)).elim

theorem Safe.noPeriod (s : G.Safe) (a : G.Down x i x) (b : G.Link x j x) : j = 0 := by
  have z : i ≠ 0 := fun e => s x (e ▸ a)
  by_cases h : j = 0
  · exact h
  have pos : ∃ n : Nat, 0 < n ∧ G.Link x n x := by
    by_cases p : 0 < j
    · exact ⟨j.toNat,by omega,by rwa [Int.toNat_of_nonneg (by omega)]⟩
    · exact ⟨(-j).toNat,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact b.rev⟩
  obtain ⟨n,u,e⟩ := pos
  apply False.elim
  apply s x
  by_cases p : 0 < i
  · have c := (a.times n u).post (e.times i.toNat).rev
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i),Int.mul_comm i] at c
    rwa [show (n:Int)*i + -((n:Int)*i) = 0 by omega] at c
  · have c := (a.times n u).post (e.times (-i).toNat)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -i),Int.mul_comm i,Int.mul_neg] at c
    rwa [show (n:Int)*i + -((n:Int)*i) = 0 by omega] at c

theorem Safe.unique (s : G.Safe) (a : G.Down y i y) (b : G.Link x j y)
    (c : G.Link x k y) : j = k := by
  have := s.noPeriod a (b.rev.add c)
  omega

end Graph
end TLCA12.Offset.Pattern
