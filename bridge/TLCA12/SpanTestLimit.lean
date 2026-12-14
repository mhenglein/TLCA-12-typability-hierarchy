import TLCA12.SpanTestShift

/-! A common finite threshold avoids cuts at every node of both initial lists of trees. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

def Eventually (P : Int → Prop) := ∃ b, ∀ M, b ≤ M → P M

theorem Eventually.map {P Q : Int → Prop} (h : Eventually P) (f : ∀ i, P i → Q i) :
    Eventually Q := by
  obtain ⟨b,g⟩ := h
  exact ⟨b, fun M e => f M (g M e)⟩

theorem Eventually.both {P Q : Int → Prop} (h : Eventually P) (f : Eventually Q) :
    Eventually (fun M => P M ∧ Q M) := by
  obtain ⟨b,l⟩ := h
  obtain ⟨c,r⟩ := f
  exact ⟨max b c,fun M e => ⟨l M (by omega),r M (by omega)⟩⟩

theorem Eventually.each (xs : List X) (P : X → Int → Prop)
    (h : ∀ x, Eventually (P x)) : Eventually (fun M => ∀ x ∈ xs, P x M) := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ g => by cases g⟩
  | cons x xs ih =>
    apply ((h x).both ih).map
    intro M f y e
    rcases List.mem_cons.mp e with rfl|a
    · exact f.1
    · exact f.2 y a

theorem noCut (w : Pair X) (A : Tree X) (j : Int) : Eventually (fun M => ¬ Cut w M A j) := by
  let P := fun x M => ∀ l, Directed w A → Same w A l (leaf x) → j+l ≤ M
  have e : ∀ x, Eventually (P x) := by
    intro x
    by_cases h : ∃ k, Same w A k (leaf x)
    · obtain ⟨k,g⟩ := h
      exact ⟨j+k,fun M a l f u => by rw [f.unique u g]; exact a⟩
    · exact ⟨0,fun _ _ l _ u => (h ⟨l,u⟩).elim⟩
  apply (Eventually.each w.xs P e).map
  rintro M a ⟨z,b,c,d⟩
  have u := a z.1 (w.fin _) _ b d
  omega

theorem noCuts (w : Pair X) (A : Tree X) (i j : Int) :
    Eventually (fun M => Opened w M A i j) :=
  (noCut w.rev A (-i)).both (noCut w A j)

noncomputable def atTime (w : Pair X) (M i j : Int) (x : X) :=
  value w M (leaf x) i j

theorem distribute (w : Pair X) (A : Tree X) (i j : Int) :
    Eventually (fun M => Eval w M A i j (act (atTime w M i j) A)) := by
  induction A with
  | leaf x => exact ⟨0,fun _ _ => evaluates _ _ _ _ _⟩
  | idx n => exact (noCuts w _ i j).map (fun _ o => .index o (Loc.refl _ _))
  | arr B C b c =>
    apply ((noCuts w (arr B C) i j).both (b.both c)).map
    rintro M ⟨o,f,g⟩
    rw [act]
    apply Eval.arrow o (Loc.refl w _)
    · simpa using f
    · simpa using g
  | all B b =>
    apply ((noCuts w (all B) i j).both b).map
    rintro M ⟨o,f⟩
    rw [act]
    apply Eval.quant o (Loc.refl w _)
    simpa using f

end TLCA12.Offset.SpanTest.Tree
