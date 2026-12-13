import TLCA12.RejoinLevels

/-!
An equivalence class may have many representatives. After fixing
the next letter it still determines both the tail class and the
level drop, even when one of the conflicting words ends in the other.
-/
namespace TLCA12.Offset.Rejoin.Fork

variable {X : Type} {u v w : List X}

inductive Linked (f : Fork X) : List X → List X → Prop where
  | refl (x) : Linked f x x
  | pair (p) : Linked f (p ++ f.left) (p ++ f.right)
  | symm {x y} : Linked f x y → Linked f y x
  | trans {x y z} : Linked f x y → Linked f y z → Linked f x z

variable {f : Fork X}

theorem sameClass (h : f.Linked u v) : f.Linked u = f.Linked v := by
  funext w
  exact propext ⟨fun g => h.symm.trans g,fun g => h.trans g⟩

theorem fromClass (h : f.Linked u = f.Linked v) : f.Linked u v := by
  rw [h]
  exact .refl _

theorem empty (h : f.Linked u v) : u = [] ↔ v = [] := by
  induction h with
  | refl => rfl
  | pair => simp [left,right]
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

abbrev Tag (X : Type) := Option X × (List X → Prop) × Nat

noncomputable def tag (f : Fork X) (w : List X) : Tag X :=
  (w.head?,f.Linked w.tail,f.level w - f.level w.tail)

/-- At the first mismatch there is a single exceptional pair of tags.
All other generators preserve tags literally. -/
noncomputable def merge (f : Fork X) (t : Tag X) : Tag X := by
  classical
  exact if t = f.tag f.right then f.tag f.left else t

private theorem merged (h : f.Linked u v) : f.merge (f.tag u) = f.merge (f.tag v) := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | pair p =>
    cases p with
    | nil => simp [merge]
    | cons a p =>
      apply congrArg
      simp only [tag,List.cons_append,List.head?_cons,List.tail_cons,Prod.mk.injEq,true_and]
      refine ⟨sameClass (.pair p),?_⟩
      have step := f.unit (a::p)
      rw [List.cons_append,List.cons_append] at step
      rw [step,f.unit]
      omega

private theorem restore (u v : Tag X) (e : f.merge u = f.merge v) (head : u.1 = v.1) :
    u = v := by
  unfold merge at e
  split at e <;> split at e
  · exact Eq.trans (by assumption) (Eq.symm (by assumption))
  · subst_vars
    exact (f.ne (Option.some.inj head.symm)).elim
  · subst_vars
    exact (f.ne (Option.some.inj head)).elim
  · exact e

theorem tails {a : X} (e : f.Linked (a::u) = f.Linked (a::v)) :
    f.Linked u = f.Linked v ∧
    f.level (a::u) - f.level u = f.level (a::v) - f.level v := by
  have h := restore _ _ (merged (fromClass e)) rfl
  exact Prod.mk.inj (Prod.mk.inj h).2

end TLCA12.Offset.Rejoin.Fork
