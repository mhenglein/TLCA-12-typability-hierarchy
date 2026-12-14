import TLCA12.PatternEval

/-! Link cancellation gives agreement. Each leaf is reached along
a link or a strict descent. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
variable {M : Nat} {t u w : Int}
variable {A B : Shape (G.Token M)}

theorem Eval.unique (e : G.Eval M x t A) (f : G.Eval M x t B) : A = B := by
  induction e generalizing B with
  | cut a =>
    cases f with
    | cut b => rfl
    | base b _ | arr b _ _ _ => exact (b a).elim
  | base a g =>
    cases f with
    | cut b => exact (a b).elim
    | base => rfl
    | arr _ b _ _ => exact (g _ _ _ b).elim
  | arr a g _ _ i j =>
    cases f with
    | cut b => exact (a b).elim
    | base _ b => exact (b _ _ _ g).elim
    | arr _ h l r =>
      obtain ⟨s,u⟩ := h.matching g
      rw [i (l.move s),j (r.move u)]

def Below (G : Graph V) (x y : V) :=
  (∃ i, G.Link x i y) ∨ G.Reaches x y

theorem Below.step (g : G.Below y z) (h : G.Down x i y) : G.Reaches x z := by
  rcases g with ⟨j,k⟩|⟨j,k⟩
  · exact ⟨_,h.post k⟩
  · exact ⟨_,h.add k⟩

theorem mapAll {P Q : X → Prop} {a : Shape X} (f : ∀ x, P x → Q x) (h : a.All P) :
    a.All Q := by
  induction a with
  | base => trivial
  | var x => exact f x h
  | arr a b l r => exact ⟨l h.1,r h.2⟩

theorem Eval.leaves (e : G.Eval M x t A) : A.All (fun p => G.Below x p.v) := by
  induction e with
  | cut a => exact Or.inl ⟨_,a.choose_spec⟩
  | base => trivial
  | arr _ h _ _ l r =>
    exact ⟨mapAll (fun _ b => Or.inr (Below.step b h.down.1)) l,
      mapAll (fun _ b => Or.inr (Below.step b h.down.2)) r⟩

end Graph
end TLCA12.Offset.Pattern
