import TLCA12.DecisionPivot

/-! Every strict walk is a nonempty succession of child steps
with arbitrary links on either side. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
variable {G : Graph V}

def Child (G : Graph V) (x y : V) := ∃ z, G.fork x y z ∨ G.fork x z y

def Step (G : Graph V) : Matrix V :=
  fun x y k => ∃ a b i j, G.Link x i a ∧ Child G a b ∧ G.Link b j y ∧ k = i+j

theorem Step.down (h : Step G x y k) : G.Down x k y := by
  obtain ⟨a,b,i,j,p,⟨z,q⟩,s,rfl⟩ := h
  have d : G.Down a 0 b := q.elim Graph.Down.left Graph.Down.right
  exact (show G.Down x i b by simpa using Graph.Down.pre p d).post s

theorem Step.before (h : G.Link x i y) (s : Step G y z j) : Step G x z (i+j) := by
  obtain ⟨a,b,k,l,p,f,q,rfl⟩ := s
  exact ⟨_,_,_,_,h.add p,f,q,by omega⟩

theorem Step.after (h : Step G x y i) (s : G.Link y j z) : Step G x z (i+j) := by
  obtain ⟨a,b,k,l,p,f,q,rfl⟩ := h
  exact ⟨_,_,_,_,p,f,q.add s,by omega⟩

theorem child (h : Child G x y) : Step G x y 0 :=
  ⟨x,y,0,0,.same x,h,.same y,rfl⟩

theorem descent {xs : List V} (fin : ∀ v, v ∈ xs) (h : G.Down x k y)
    (l : G.Link u i x) (r : G.Link y j v) : Elim (Step G) xs u v (i+k+j) := by
  induction h generalizing u v i j with
  | left h => exact Elim.base ((Step.before l (child ⟨_,.inl h⟩)).after r) _
  | right h => exact Elim.base ((Step.before l (child ⟨_,.inr h⟩)).after r) _
  | pre p _ ih => simpa only [Int.add_assoc] using ih (l.add p) r
  | post _ p ih => simpa only [Int.add_assoc] using ih l (p.add r)
  | @add x a z b y _ _ ih jh =>
    have h := Elim.closed (R := Step G) (fin z) (ih l (.same z)) (jh (.same z) r)
    simpa only [Int.add_zero,Int.zero_add,Int.add_assoc] using h

theorem elim_iff {xs : List V} (fin : ∀ v, v ∈ xs) :
    Elim (Step G) xs x y k ↔ G.Down x k y := by
  refine ⟨?_,fun h => by simpa using descent fin h (.same x) (.same y)⟩
  apply Elim.le (S := fun x y k => G.Down x k y)
  · exact fun ⦃_ _ _⦄ h => h.down
  · exact fun _ ⦃_ _ _ _⦄ a b => a.add b

end TLCA12.Offset.Pattern.Decision
