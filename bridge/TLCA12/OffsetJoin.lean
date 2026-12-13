import TLCA12.SchemeExamples

/-!
Finite joins for the partially commuting words used by the substitution
criterion.  The useful invariant is stronger than a common extension: every
dependent projection of the join is already a projection of one input.
-/
namespace TLCA12.Offset
open TLCA12.Scheme

variable {X : Type} [DecidableEq X] {D : Alphabet X} {ws : List (List X)}

private def Comparable (a b : List X) := a <+: b ∨ b <+: a

private theorem watch_append (a b : X) (u v : List X) :
    watch a b (u ++ v) = watch a b u ++ watch a b v := by
  exact List.filter_append _ _

private theorem apart_watch_empty {x y : List X}
    (h : Apart D x y) (a b : X) (dep : D.dep a b) :
    watch a b x = [] ∨ watch a b y = [] := by
  by_cases hx : watch a b x = []
  · exact Or.inl hx
  · apply Or.inr
    apply Classical.byContradiction
    intro hy
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil (watch a b y) hy
    have zx := (List.mem_filter.mp hq).2
    simp only [decide_eq_true_eq] at zx
    have zm := (List.mem_filter.mp hq).1
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil (watch a b x) hx
    have zy := (List.mem_filter.mp hp).2
    simp only [decide_eq_true_eq] at zy
    have qm := (List.mem_filter.mp hp).1
    rcases zx with eqa | eqb
    · rcases zy with epa | epb
      · exact (h _ (by simpa [epa] using qm) _ (by simpa [eqa] using zm)
          (by simpa [eqa, epa] using D.same a)).elim
      · exact (h _ (by simpa [epb] using qm) _ (by simpa [eqa] using zm)
          (by simpa [eqa, epb] using D.flip dep)).elim
    · rcases zy with epa | epb
      · exact (h _ (by simpa [epa] using qm) _ (by simpa [eqb] using zm)
          (by simpa [eqb, epa] using dep)).elim
      · exact (h _ (by simpa [epb] using qm) _ (by simpa [eqb] using zm)
          (by simpa [eqb, epb] using D.same b)).elim

private theorem join_suffix {x y p : List X} (h : Apart D x y)
    (a b : X) (dep : D.dep a b) :
    watch a b (p ++ x ++ y) = watch a b (p ++ x) ∨
      watch a b (p ++ x ++ y) = watch a b (p ++ y) := by
  obtain hx | hy := apart_watch_empty h a b dep
  · right
    simp [watch_append, List.append_assoc, hx]
  · left
    simp [watch_append, List.append_assoc, hy]

private theorem pair_join (u v : List X) (h : Compatible D u v) :
    ∃ z, (∃ s, Same D (u ++ s) z) ∧ (∃ s, Same D (v ++ s) z) ∧
      ∀ a b, D.dep a b →
        watch a b z = watch a b u ∨ watch a b z = watch a b v := by
  obtain ⟨p,x,y,hu,hv,apart⟩ := factor h
  let z := p ++ x ++ y
  have hu' : Same D (u ++ y) z := by
    rw [show z = (p ++ x) ++ y by simp [z, List.append_assoc]]
    exact Same.post hu y
  have hv' : Same D (v ++ x) z := by
    have hswap : Same D ((p ++ y) ++ x) ((p ++ x) ++ y) := by
      simpa only [List.append_assoc] using (Same.pre (exchange apart) p).symm
    simpa [z] using Same.trans (Same.post hv x) hswap
  refine ⟨z,⟨y,hu'⟩,⟨x,hv'⟩,?_⟩
  intro a b dep
  obtain hx | hy := join_suffix apart a b dep
  · left
    exact hx.trans (hu.watch_eq dep).symm
  · right
    exact hy.trans (hv.watch_eq dep).symm

private def Family (ws : List (List X)) : Prop :=
  ∃ z, (∀ u ∈ ws, ∃ s, Same D (u ++ s) z) ∧
    ∀ a b, D.dep a b →
      watch a b z = [] ∨ ∃ u ∈ ws, watch a b z = watch a b u

private theorem family_nonempty {ws : List (List X)} (hne : ws ≠ [])
    (pair : ∀ u ∈ ws, ∀ v ∈ ws, Compatible D u v) : Family (D := D) ws := by
  induction ws with
  | nil => contradiction
  | cons u us ih =>
    by_cases hus : us = []
    · subst us
      refine ⟨u,?_,?_⟩
      · intro v hv
        have e : v = u := by simpa using hv
        subst v
        exact ⟨[],by simpa using (Same.refl u)⟩
      · intro a b dep
        exact Or.inr ⟨u,List.mem_cons_self,rfl⟩
    · obtain ⟨z,old,rep⟩ := ih hus (fun x hx y hy =>
        pair x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have uz : Compatible D z u := by
        intro a b dep
        obtain hz | ⟨w,hw,hz⟩ := rep a b dep
        · rw [hz]
          exact Or.inl List.nil_prefix
        · rw [hz]
          exact pair w (List.mem_cons_of_mem u hw) u List.mem_cons_self a b dep
      obtain ⟨q,qu,qz,qrep⟩ := pair_join z u uz
      refine ⟨q,?_ ,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact qz
        · obtain ⟨s,hs⟩ := old v hv
          obtain ⟨t,ht⟩ := qu
          refine ⟨s ++ t,?_⟩
          rw [← List.append_assoc]
          exact Same.trans (Same.post hs t) ht
      · intro a b dep
        obtain hq | hq := qrep a b dep
        · obtain hz | ⟨v,hv,hz⟩ := rep a b dep
          · exact Or.inl (hq.trans hz)
          · exact Or.inr ⟨v,List.mem_cons.mpr (Or.inr hv),hq.trans hz⟩
        · exact Or.inr ⟨u,List.mem_cons_self,hq⟩

theorem commonList :
    (∀ u ∈ ws, ∀ v ∈ ws, Compatible D u v) ↔
      ∃ z, ∀ u ∈ ws, ∃ s, Same D (u ++ s) z := by
  constructor
  · intro h
    by_cases hne : ws = []
    · subst ws; exact ⟨[],by simp⟩
    · obtain ⟨z,ext,_⟩ := family_nonempty hne h
      exact ⟨z,ext⟩
  · rintro ⟨z,ext⟩ u hu v hv a b dep
    obtain ⟨s,hs⟩ := ext u hu
    obtain ⟨t,ht⟩ := ext v hv
    have hu' : watch a b u <+: watch a b z := by
      rw [← hs.watch_eq dep]
      simp only [watch_append]
      exact List.prefix_append _ _
    have hv' : watch a b v <+: watch a b z := by
      rw [← ht.watch_eq dep]
      simp only [watch_append]
      exact List.prefix_append _ _
    exact List.prefix_or_prefix_of_prefix hu' hv'

theorem leastList
    (h : ∀ u ∈ ws, ∀ v ∈ ws, Compatible D u v) :
    ∃ z, (∀ u ∈ ws, ∃ s, Same D (u ++ s) z) ∧
      ∀ a b, D.dep a b →
        watch a b z = [] ∨ ∃ u ∈ ws, watch a b z = watch a b u := by
  by_cases hne : ws = []
  · subst ws
    exact ⟨[],by simp,by intro a b dep; exact Or.inl rfl⟩
  · exact family_nonempty hne h

end TLCA12.Offset
