import TLCA12.PatternToken

/-! Periodic classes need no threshold. For an endpoint with any strict
return, there is at most one link shift from a specified start. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}

private theorem uniform (xs : List V) (f : V → Int → Prop)
    (p : ∀ x, ∃ n : Nat, ∀ i, f x i → i.natAbs ≤ n) :
    ∃ n : Nat, ∀ x ∈ xs, ∀ i, f x i → i.natAbs ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,u⟩ := p x
    obtain ⟨n,v⟩ := ih
    refine ⟨m+n,?_⟩
    intro y a i h
    rcases List.mem_cons.mp a with rfl|b
    · exact Nat.le_trans (u i h) (by omega)
    · exact Nat.le_trans (v y b i h) (by omega)

theorem Safe.initial (s : G.Safe) {xs : List V} (fin : ∀ v, v ∈ xs) :
    ∃ M : Nat, ∀ x, G.Free M x 0 := by
  let F (x y : V) (i : Int) := G.Link x i y ∧ ∃ j, G.Down y j y
  have bound (x y) : ∃ n : Nat, ∀ i, F x y i → i.natAbs ≤ n := by
    by_cases h : ∃ i, F x y i
    · obtain ⟨i,e,j,a⟩ := h
      refine ⟨i.natAbs,fun k f => ?_⟩
      rw [s.unique a f.1 e]
      exact Nat.le_refl _
    · exact ⟨0,fun i f => (h ⟨i,f⟩).elim⟩
  let H (x : V) (i : Int) := ∃ y, F x y i
  have one (x) : ∃ n : Nat, ∀ i, H x i → i.natAbs ≤ n := by
    obtain ⟨n,f⟩ := uniform xs (F x) (bound x)
    exact ⟨n,by rintro i ⟨y,e⟩; exact f y (fin y) i e⟩
  obtain ⟨M,g⟩ := uniform xs H one
  refine ⟨M,?_⟩
  rintro x ⟨p,h⟩
  obtain ⟨i,d,q⟩ := p.stop
  have e := g x (fin x) (p.time-0) ⟨p.v,h,i,d⟩
  omega

end Graph
end TLCA12.Offset.Pattern
