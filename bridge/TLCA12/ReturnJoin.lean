import TLCA12.CyclicSync

/-! Trace cancellation and the most general common extension. -/
namespace TLCA12.Offset.Return
open Scheme

variable {X : Type} [DecidableEq X] {D : Alphabet X}
  {u v s t : List X}

theorem same_of_watch (h : ∀ a b, D.dep a b → watch a b u = watch a b v) :
    Same D u v := by
  obtain ⟨z,p⟩ := Cyclic.divides (p := v) (q := u)
    (fun a b dep => by rw [h a b dep]; exact List.prefix_refl _)
  cases z with
  | nil => simpa using p
  | cons a z =>
    have eq := (h a a (D.same a)).symm.trans (p.watch_eq (D.same a))
    simp [watch] at eq

theorem cancel (e : Same D (u ++ s) (u ++ t)) : Same D s t := by
  apply same_of_watch
  intro a b dep
  have eq := e.watch_eq dep
  simpa [watch] using eq

theorem overlap (e : Same D (u ++ s) (v ++ t)) : Compatible D u v := by
  intro a b dep
  have eq := e.watch_eq dep
  simp only [watch,List.filter_append] at eq
  exact List.prefix_or_prefix_of_prefix
    (List.prefix_append (watch a b u) (watch a b s)) ⟨watch a b t,eq.symm⟩

theorem join (ok : Compatible D u v) :
    ∃ x y, Same D (u ++ x) (v ++ y) ∧
      ∀ s t, Same D (u ++ s) (v ++ t) →
        ∃ q, Same D s (x ++ q) ∧ Same D t (y ++ q) := by
  obtain ⟨x,⟨y,h⟩,proj⟩ := Dual.residual ok
  refine ⟨x,y,h,?_⟩
  intro s t e
  have pre : ∀ a b, D.dep a b → watch a b x <+: watch a b s := by
    intro a b dep
    rw [proj a b dep]
    have eq := e.watch_eq dep
    simp only [watch,List.filter_append] at eq
    have left : watch a b v <+: watch a b u ++ watch a b s := ⟨watch a b t,eq.symm⟩
    have le := Cyclic.dropMono left (watch a b u).length
    rwa [List.drop_left] at le
  obtain ⟨q,p⟩ := Cyclic.divides pre
  refine ⟨q,p,cancel (u := v) ?_⟩
  have lift := h.post q
  rw [List.append_assoc,List.append_assoc] at lift
  exact e.symm.trans ((p.pre u).trans lift)

end TLCA12.Offset.Return
