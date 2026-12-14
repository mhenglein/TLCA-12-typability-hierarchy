import TLCA12.SpanTestDirection

/-! A term with only one bias has unique time offsets to any fixed spelling. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int}

theorem Loc.periodic (h : Same w A k A) (z : k ≠ 0) : Bias w A := by
  have a : ∃ l, Same w A l A ∧ 0 < l := by
    by_cases b : 0 < k
    · exact ⟨k,h,b⟩
    · exact ⟨-k,h.symm,by omega⟩
  obtain ⟨l,g,f⟩ := a
  obtain ⟨d,hd,n,hn,v⟩ := g.turn f
  exact Bias.make (Nat.le_refl _) hd hn hn ((v n (Int.le_refl _)).unique .root).symm

def Directed (w : Pair X) (A : Tree X) := Bias w A ∧ ¬ Bias w.rev A

theorem Directed.pass (a : Directed w A) (h : Same w A k B) : Directed w B :=
  ⟨a.1.pass h,fun b => a.2 (b.pass h.symm.flip)⟩

theorem Directed.unique (a : Directed w A) (h : Same w A k B) (g : Same w A l B) :
    k = l := by
  by_cases b : k = l
  · exact b
  exact (a.2 ((h.trans g.symm).flip.periodic (by omega))).elim

theorem Loc.oriented (h : Loc w A k p A) (z : 0 < k) (f : p ≠ []) : Directed w A :=
  ⟨h.forward z f,h.noReverse z f⟩

theorem Loc.noOpposite (h : Loc w A k p A) (a : p ≠ []) (z : 0 < k)
    {r : Path} {d : Int} (g : Loc w A d r B)
    (v : Loc w B l q B) (b : q ≠ []) : 0 < l := by
  have n := v.neZero b
  by_cases k : 0 < l
  · exact k
  exact (v.flip.noReverse (by omega) b ((h.forward z a).pass g)).elim

end TLCA12.Offset.SpanTest.Tree
