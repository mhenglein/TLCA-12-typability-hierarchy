import TLCA12.PatternForm

/-! One vertex per subexpression retains all sharing. Conversion on
forks is sufficient even for the reverse implication. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

theorem roots (h : (a,b) ∈ ps) : a ∈ ps.nodes ∧ b ∈ ps.nodes :=
  ⟨List.mem_flatMap.mpr ⟨_,h,List.mem_append_left _ (Form.mem a)⟩,
    List.mem_flatMap.mpr ⟨_,h,List.mem_append_right _ (Form.mem b)⟩⟩

theorem children (h : Form.arr a b ∈ ps.nodes) : a ∈ ps.nodes ∧ b ∈ ps.nodes := by
  obtain ⟨⟨u,v⟩,e,f⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp f with g|g
  · obtain ⟨l,t⟩ := Form.children g
    exact ⟨List.mem_flatMap.mpr ⟨_,e,List.mem_append_left _ l⟩,
      List.mem_flatMap.mpr ⟨_,e,List.mem_append_left _ t⟩⟩
  · obtain ⟨l,t⟩ := Form.children g
    exact ⟨List.mem_flatMap.mpr ⟨_,e,List.mem_append_right _ l⟩,
      List.mem_flatMap.mpr ⟨_,e,List.mem_append_right _ t⟩⟩

open Classical in
noncomputable def holes (A : ps.Vertex → Ty K) (x : X) :=
  if h : Form.hole x ∈ ps.nodes then A ⟨.hole x,h⟩ else defaultTy K

theorem expand {A : ps.Vertex → Ty K}
    (h : ∀ ⦃x a b⦄, ps.graph.fork x a b → (A x).Conv (.arr (A a) (A b)))
    (u : a ∈ ps.nodes) : (A ⟨a,u⟩).Conv (a.read (holes A)) := by
  induction a with
  | hole x =>
    simp only [Form.read,holes,u,↓reduceDIte]
    exact .refl _
  | arr a b i j =>
    obtain ⟨l,t⟩ := children u
    exact (h (x := ⟨_,u⟩) (a := ⟨_,l⟩) (b := ⟨_,t⟩) rfl).trans (.arr (i l) (j t))

theorem equivalent : ps.Solvable r ↔ ps.graph.Solution r := by
  constructor
  · rintro ⟨K,f,s,t,d,ok,fs,ft,c,u⟩
    refine ⟨K,fun v => v.val.read f,s,t,d,fun v => Form.read.ok ok _,fs,ft,c,?_,?_⟩
    · intro x a b e
      change x.val = Form.arr a.val b.val at e
      dsimp only
      rw [e]
      exact .refl _
    · intro x y h
      exact u _ _ h
  · rintro ⟨K,A,s,t,d,ok,fs,ft,c,h,u⟩
    refine ⟨K,holes A,s,t,d,?_,fs,ft,c,?_⟩
    · intro x
      rw [holes]
      split
      · exact ok _
      · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · intro a b e
      obtain ⟨l,m⟩ := roots e
      have g := u (x := ⟨_,l⟩) (y := ⟨_,m⟩) e
      exact ((expand h l).sub s).symm.trans (g.trans ((expand h m).sub t))

end Pairs
end TLCA12.Offset.Pattern
