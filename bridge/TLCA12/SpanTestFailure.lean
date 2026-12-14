import TLCA12.SpanTestAgree

/-! Any failed evaluation has a failing variable. From a failing variable we can move to a strict descendant. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

def Bad (w : Pair X) (M : Int) (A : Tree X) (i j : Int) :=
  ∀ U, ¬ Eval w M A i j U

theorem Bad.opened (h : Bad w M A i j) : Opened w M A i j :=
  ⟨fun f => h _ (.free f),fun f => h _ (.bind f)⟩

theorem Bad.pass (h : Bad w M A i j) (e : Same w A k B) : Bad w M B (i+k) (j+k) := by
  intro U v
  have a := v.pass e.symm
  rw [show i+k+-k = i by omega,show j+k+-k = j by omega] at a
  exact h _ a

theorem Bad.leafBelow (h : Bad w M A i j) : ∃ x p, At A p (leaf x) ∧ Bad w M (leaf x) i j := by
  induction A with
  | leaf x => exact ⟨x,[],.root,h⟩
  | idx n => exact (h _ (.index h.opened (Loc.refl w _))).elim
  | arr B C b c =>
    by_cases u : Bad w M B i j
    · obtain ⟨x,p,e,f⟩ := b u
      exact ⟨x,false::p,.left e,f⟩
    by_cases v : Bad w M C i j
    · obtain ⟨x,p,e,f⟩ := c v
      exact ⟨x,true::p,.right e,f⟩
    obtain ⟨L,a⟩ := Classical.not_forall.mp u
    obtain ⟨R,d⟩ := Classical.not_forall.mp v
    exact (h _ (.arrow h.opened (Loc.refl w _) (L := L) (R := R)
      (by simpa using a) (by simpa using d))).elim
  | all B b =>
    by_cases u : Bad w M B i j
    · obtain ⟨x,p,e,f⟩ := b u
      exact ⟨x,false::p,.under e,f⟩
    obtain ⟨L,a⟩ := Classical.not_forall.mp u
    exact (h _ (.quant h.opened (Loc.refl w _) (L := L) (by simpa using a))).elim

theorem Bad.further (h : Bad w M A i j) :
    ∃ x k p, p ≠ [] ∧ Loc w A k p (leaf x) ∧ Bad w M (leaf x) (i+k) (j+k) := by
  have g : ¬ Blank w A := fun b => h _ (.base h.opened b)
  obtain ⟨k,g⟩ := Classical.not_forall.mp g
  obtain ⟨B,g⟩ := Classical.not_forall.mp g
  obtain ⟨e,f⟩ := Classical.not_imp.mp g
  obtain ⟨x,p,r,b⟩ := (h.pass e).leafBelow
  refine ⟨x,k,p,?_,by simpa using e.add (r.loc w),b⟩
  intro a
  subst p
  exact f ⟨x,(r.unique .root).symm⟩

end TLCA12.Offset.SpanTest.Tree
