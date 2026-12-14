import TLCA12.PatternSufficient
import TLCA12.PatternSize

/-! Opposite signs on reachable strict returns require two distinct
vertices bearing arrows. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}

theorem Below.trans {x y z : V} (p : G.Below x y) (q : G.Below y z) : G.Below x z := by
  rcases p with ⟨_,e⟩|⟨_,e⟩
  · rcases q with ⟨_,g⟩|⟨_,g⟩
    · exact Or.inl ⟨_,e.add g⟩
    · exact Or.inr ⟨_,.pre e g⟩
  · exact Or.inr (q.step e)

def Branch (G : Graph V) (v : V) := ∃ a b, G.fork v a b

theorem Down.passes (h : G.Down x i y) :
    ∃ v, G.Branch v ∧ G.Below x v ∧ G.Reaches v y := by
  induction h with
  | left e => exact ⟨_,⟨_,_,e⟩,Or.inl ⟨_,.same _⟩,_,.left e⟩
  | right e => exact ⟨_,⟨_,_,e⟩,Or.inl ⟨_,.same _⟩,_,.right e⟩
  | pre e _ i =>
    obtain ⟨v,h,f,g⟩ := i
    exact ⟨v,h,Below.trans (Or.inl ⟨_,e⟩) f,g⟩
  | post _ e i =>
    obtain ⟨v,h,f,_,k⟩ := i
    exact ⟨v,h,f,_,k.post e⟩
  | add _ e i _ =>
    obtain ⟨v,h,f,_,k⟩ := i
    exact ⟨v,h,f,_,k.add e⟩

theorem Safe.uniqueBranch (s : G.Safe)
    (h : ∀ x y, G.Branch x → G.Branch y → x = y) : G.Aligned := by
  intro x y i j k a b c
  apply s.back a c b
  obtain ⟨v,f,_,_,l⟩ := a.passes
  obtain ⟨w,g,d,_⟩ := c.passes
  obtain rfl := h v w f g
  rcases d with ⟨_,e⟩|⟨_,e⟩
  · exact ⟨_,.pre e l⟩
  · exact ⟨_,e.add l⟩

end Graph
end TLCA12.Offset.Pattern
