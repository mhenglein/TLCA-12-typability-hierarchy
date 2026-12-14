import TLCA12.LiftSiteGraph

/-! A schedule need not assign the same word to all users. The shortest
extension that reaches a supplier works for all of them as a prefix.
Unused ports can take the sending type itself. -/
namespace TLCA12.Offset.LiftSite.Mark
open FomegaCollapse Scheme Return

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {i : Nat} {S : Action D i K} {m : Mark G C} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  [DecidableEq X] [DecidableEq C] {s : V × C → List X}

theorem input (ok : ∀ z, Aligned D m.sites s z) (ht : Realizes G p S A B) (e : E) :
    ∃ (T : Con K .star) (f : C → List X), T.Fits i ∧
      (∀ v, e ∈ G.slots v → T = B e ∧ ∀ c, ∃ q, Same D (s (v,c)) (f c ++ q)) ∧
      ∃ z, Ranked i [(S.run (s (G.src e,m.send e)) (A (G.src e))).sub (S.seq z)]
                     (.var 0) (S.run (f (m.recv e)) T) := by
  by_cases used : ∃ v, e ∈ G.slots v
  · obtain ⟨v,mem⟩ := used
    obtain ⟨w,t,_,first⟩ := atPort ok mem
    obtain ⟨x,y,eq,least⟩ := Return.join (overlap first)
    let f (c : C) := if m.recv e = c then G.take e ++ x else []
    refine ⟨B e,f,ht.input e,?_,y,?_⟩
    · intro u hu
      refine ⟨rfl,?_⟩
      intro c
      by_cases hc : m.recv e = c
      · subst c
        obtain ⟨a,b,right,left⟩ := atPort ok hu
        obtain ⟨q,hq,_⟩ := least a b left
        exact ⟨q,by simpa [f] using right.trans (hq.pre (G.take e))⟩
      · exact ⟨s (u,c),by simp only [f,ite_eq_right hc,List.nil_append]; exact .refl _⟩
    · have use := act (ht.edge e) S x
      rw [← S.apply_append,← S.apply_append] at use
      rw [S.seq_eq,← S.apply_append,show f (m.recv e) = G.take e ++ x by simp [f]]
      apply changeInput _ use
      exact .conv (.var rfl (S.fit _ (ht.out _))) (S.congr eq _).symm (S.fit _ (ht.out _))
  · let a := s (G.src e,m.send e)
    refine ⟨A (G.src e),fun _ => a,ht.out _,fun v mem => (used ⟨v,mem⟩).elim,[],?_⟩
    rw [S.seq_eq,Action.run]
    exact .var rfl (S.fit _ (ht.out _))

end TLCA12.Offset.LiftSite.Mark
