import TLCA12.LiftSiteCriterion

/-! Give the same tag to a port and all its users. Tags are fresh
leading letters dependent with every letter. Removing the leading
tags preserves solutions and puts the tags into the declarations. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme

variable {V E X J C : Type} {D : Alphabet X} {G : Diagram V E X}
  {p : V → Option Tm} {i : Nat}

structure Tags (G : Diagram V E X) (J : Type) where
  vertex : V → J
  port : E → J
  shared : ∀ v e, e ∈ G.slots v → port e = vertex v

namespace Tags

def alphabet (J : Type) (D : Alphabet X) : Alphabet (J ⊕ X) where
  dep
    | .inr a, .inr b => D.dep a b
    | _, _ => True
  same
    | .inl _ => trivial
    | .inr a => D.same a
  flip := by
    rintro (_|a) (_|b) h
    · trivial
    · trivial
    · trivial
    · exact D.flip h

def word (j : J) (u : List X) : List (J ⊕ X) := .inl j :: u.map Sum.inr

def diagram (t : Tags G J) : Diagram V E (J ⊕ X) :=
  ⟨G.slots,G.src, fun e => word (t.vertex (G.src e)) (G.give e),
    fun e => word (t.port e) (G.take e)⟩

def code (t : Tags G J) (m : Mark G C) : Mark t.diagram C :=
  ⟨m.send,m.recv⟩

def forget {K : List Kind} (S : Action (alphabet J D) i K) : Action D i K :=
  ⟨fun x => S.op (.inr x),fun _ => S.fits _,fun _ _ h => S.swap (.inr _) (.inr _) h⟩

private theorem suffix {K : List Kind} (S : Action (alphabet J D) i K)
    (u : List X) (A : Con K .star) : S.run (u.map Sum.inr) A = (forget S).run u A := by
  induction u generalizing A with
  | nil => rfl
  | cons a u ih => exact ih (A.sub (S.op (.inr a)))

theorem strip (t : Tags G J) (h : At (alphabet J D) i t.diagram p) : At D i G p := by
  obtain ⟨K,S,A,B,ht⟩ := h
  refine ⟨K,forget S,fun v => (A v).sub (S.op (.inl (t.vertex v))),
    fun e => (B e).sub (S.op (.inl (t.port e))),fun v => (ht.out v).sub (S.fits _),
    fun e => (ht.input e).sub (S.fits _),?_,?_⟩
  · intro v a eq
    have step := (ht.term v a eq).sub _ (S.fits (.inl (t.vertex v)))
    rw [List.map_map] at step
    have same : (G.slots v).map (fun e => (B e).sub (S.op (.inl (t.port e)))) =
        (G.slots v).map (Con.sub (S.op (.inl (t.vertex v))) ∘ B) := by
      apply List.map_congr_left
      intro e he
      rw [t.shared v e he]
      rfl
    rw [same]
    exact step
  · intro e
    simpa only [diagram,word,Action.run,suffix] using ht.edge e

end Tags
end TLCA12.Offset.LiftSite
