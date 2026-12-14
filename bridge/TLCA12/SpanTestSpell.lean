import TLCA12.SpanTestAlphabet

/-! Commutation up to constructor beta becomes literal commutation on the source trees. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

def Spells (s : KSub K K) (a : Action (Var K)) :=
  (∀ x, Closed 0 (a x)) ∧ ∀ x, write (put K) (a x) = s x

variable {s t : KSub K K} {a b : Action (Var K)}

theorem spell (u : KSub.Fits 0 s) : ∃ a, Spells s a := by
  have h := fun x : Var K => onto (u x (Nat.le_refl 0))
  exact ⟨fun x => (h x).choose,fun x => (h x).choose_spec.1,fun x => (h x).choose_spec.2⟩

theorem Spells.apply (g : Spells s a) (T : Tree (Var K)) :
    write (put K) (Tree.act a T) = (write (put K) T).sub s := by
  rw [write.actTree _ g.1,write.sub]
  simp only [g.2,put,Con.sub]

theorem commuteTrees (g : Spells s a) (h : Spells t b)
    (us : KSub.Fits 0 s) (ut : KSub.Fits 0 t) (c : Commute s t) : Tree.Comm a b := by
  have eq (x : Var K) : Tree.act b (a x) = Tree.act a (b x) := by
    apply faithful ((closed_act h.1 _ _).mpr (g.1 x)) ((closed_act g.1 _ _).mpr (h.1 x))
    rw [h.apply,g.apply,g.2,h.2]
    exact Spine.normal_unique (c (.var x)) (Spine.safe_of_fits ((us x (Nat.le_refl 0)).sub ut))
      (Spine.safe_of_fits ((ut x (Nat.le_refl 0)).sub us))
  intro A
  rw [act_act,act_act,funext eq]

theorem asTrees (h : Bounded 0 K) (us : KSub.Fits 0 s) (ut : KSub.Fits 0 t)
    (c : Commute s t) :
    ∃ w : Tree.Pair (Var K), Spells s w.s ∧ Spells t w.t := by
  obtain ⟨xs,f⟩ := enumerate h
  obtain ⟨a,g⟩ := spell us
  obtain ⟨b,d⟩ := spell ut
  exact ⟨⟨a,b,commuteTrees g d us ut c,xs,f,g.1,d.1⟩,g,d⟩

end TLCA12.Offset.SpanTest
