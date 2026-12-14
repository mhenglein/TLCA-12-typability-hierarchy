import TLCA12.PatternSigns

/-! Opposite strict returns imply a genuine loss of reachable vertices. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}

theorem Down.move (e : G.Link x i y) (f : G.Down y j y) : G.Down x j x := by
  have p := (Down.pre e f).post e.rev
  rwa [show i+j+ -i = j by omega] at p

def Reaches (G : Graph V) (x y : V) := ∃ i, G.Down x i y

theorem Safe.back (s : G.Safe) (a : G.Down x i x) (b : G.Down y j y)
    (c : G.Down x k y) (d : G.Reaches y x) : 0 < i ↔ 0 < j := by
  obtain ⟨l,r⟩ := d
  have f := c.add r
  have g := r.add c
  rw [Int.add_comm l k] at g
  exact ⟨fun u => s.sameSign g b (s.sameSign a f u),
    fun u => s.sameSign f a (s.sameSign b g u)⟩

open Classical in
noncomputable def height (G : Graph V) (xs : List V) (x : V) :=
  xs.countP (fun v => decide (G.Reaches x v))

theorem height.le {xs : List V} (h : G.Down x k y) : G.height xs y ≤ G.height xs x := by
  classical
  unfold height
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    have sub : G.Reaches y a → G.Reaches x a := by
      rintro ⟨i,f⟩
      exact ⟨_,h.add f⟩
    simp only [List.countP_cons,decide_eq_true_eq]
    split <;> split <;> first | omega | contradiction | grind

theorem height.lt {xs : List V} (h : G.Down x k y) (a : G.Down x i x) (r : ¬G.Reaches y x)
    (fin : x ∈ xs) : G.height xs y < G.height xs x := by
  classical
  induction xs with
  | nil => cases fin
  | cons b xs ih =>
    rcases List.mem_cons.mp fin with e|u
    · subst b
      have c : G.Reaches x x := ⟨_,a⟩
      have j := height.le (xs := xs) h
      unfold height at *
      simp only [List.countP_cons,decide_eq_true_eq,c,r,↓reduceIte]
      omega
    · have sub : G.Reaches y b → G.Reaches x b := by
        rintro ⟨i,f⟩
        exact ⟨_,h.add f⟩
      have z := ih u
      unfold height at *
      simp only [List.countP_cons,decide_eq_true_eq]
      split <;> split <;> first | omega | contradiction | grind

end Graph
end TLCA12.Offset.Pattern
