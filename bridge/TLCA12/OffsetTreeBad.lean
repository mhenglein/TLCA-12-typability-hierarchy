import TLCA12.OffsetTree

/-! Incompatible paths force a failure of simultaneous cut.
All unused branches can themselves be filled by normal programs. -/
namespace TLCA12.Offset.Composition
open FomegaCollapse Scheme Fan

variable {X : Type} {r : Nat} {K : List Kind} {D : Alphabet X}
  {n : Nat} {w : Fin n → List X} {t : Fin n → Shape X}
  {U : Shape X} {A : Con K .star} {a b : List X} {m : Tm} {S : Action D r K}

private def Builds (S : Action D r K) (U : Shape X) (m : Tm) (A : Con K .star) :=
  ∃ p : Program, p.normal ∧ p.value = m ∧ Typed S U p A

private def endo (K : List Kind) := Con.arr (name K) (name K)

private theorem stable (S : Action D r K) (u : List X) :
    S.run u (name K) = name K ∧ S.run u (endo K) = endo K := by
  rw [← S.seq_eq,← S.seq_eq]
  exact ⟨rfl,rfl⟩

private theorem ignore (S : Action D r K) (U : Shape X) : Builds S U delta (endo K) := by
  induction U with
  | @node n w t ih =>
    obtain ⟨p,h⟩ := Classical.axiomOfChoice ih
    refine ⟨.node delta p,⟨by simp [delta,Tm.Normal],fun i => (h i).1⟩,rfl,?_⟩
    refine .node (B := fun _ => endo K) ?_ (fun _ => ⟨good _ _,good _ _⟩) ?_
    · exact (duplicate K r).rename id (by simp)
    · intro i
      rw [(stable S _).2]
      exact (h i).2.2

private theorem readSlot (B : Fin n → Con K .star) (fit : ∀ i, (B i).Fits r) (i : Fin n) :
    Ranked r (List.ofFn B) (.var i.val) (B i) :=
  .var (by simp) (fit i)

private theorem pass (i : Fin n) (fit : A.Fits r)
    (g : Builds S (t i) m (S.run (w i) A)) :
    Builds S (.node w t) m A := by
  let B (j) := if j = i then A else endo K
  have atI : B i = A := ite_eq_left rfl
  have f : ∀ j, (B j).Fits r := by
    intro j
    unfold B
    split
    · exact fit
    · exact ⟨good _ _,good _ _⟩
  have branches (j) : ∃ p : Program, p.normal ∧ (j = i → p.value = m) ∧
      Typed S (t j) p (S.run (w j) (B j)) := by
    by_cases h : j = i
    · subst j
      obtain ⟨p,norm,eval,hp⟩ := g
      rw [atI]
      exact ⟨p,norm,fun _ => eval,hp⟩
    · obtain ⟨p,norm,_,hp⟩ := ignore S (t j)
      rw [show B j = endo K from ite_eq_right h,(stable S _).2]
      exact ⟨p,norm,fun e => (h e).elim,hp⟩
  obtain ⟨p,h⟩ := Classical.axiomOfChoice branches
  refine ⟨.node (.var i.val) p,⟨trivial,fun j => (h j).1⟩,?_,?_⟩
  · simpa [Program.value,Tm.sub] using (h i).2.1 rfl
  · exact .node (atI ▸ readSlot B f i) f (fun j => (h j).2.2)

/-- Route the chosen leaf to the current root through variable programs. -/
private theorem route (h : a ∈ U.words) (f : A.Fits r) (e : S.run a A = endo K) :
    Builds S U delta A := by
  induction U generalizing a A with
  | node w t ih =>
    rcases words_node.mp h with rfl | ⟨i,u,hg,rfl⟩
    · change A = _ at e
      rw [e]
      exact ignore _ _
    · rw [S.apply_append] at e
      exact pass i f (ih i hg (S.fit _ f) e)

private theorem fork {i j : Fin n} (ne : i ≠ j) (fa : A.Fits r)
    (l : Builds S (t i) delta (S.run (w i) (.arr A (name K))))
    (g : Builds S (t j) delta (S.run (w j) A)) :
    Builds S (.node w t) (.ap delta delta) (name K) := by
  let B (k) := if k = i then Con.arr A (name K) else if k = j then A else endo K
  have hi : B i = .arr A (name K) := ite_eq_left rfl
  have hj : B j = A := by simp [B,ne.symm]
  have fit : ∀ k, (B k).Fits r := by
    intro k
    unfold B
    split
    · exact ⟨fa,good _ _⟩
    split
    · exact fa
    · exact ⟨good _ _,good _ _⟩
  have branches (k) : Builds S (t k) delta (S.run (w k) (B k)) := by
    by_cases e : k = i
    · subst k
      rwa [hi]
    by_cases d : k = j
    · subst k
      rwa [hj]
    rw [show B k = endo K by simp [B,e,d],(stable S _).2]
    exact ignore _ _
  obtain ⟨p,h⟩ := Classical.axiomOfChoice branches
  refine ⟨.node (.ap (.var i.val) (.var j.val)) p,
    ⟨by simp [Tm.Normal],fun k => (h k).1⟩,?_,?_⟩
  · simp [Program.value,Tm.sub,(h i).2.1,(h j).2.1]
  · have op := readSlot B fit i
    have arg := readSlot B fit j
    rw [hi] at op
    rw [hj] at arg
    exact .node (.ap op arg) fit (fun k => (h k).2.2)

variable [DecidableEq X]

/-- Find the first branching point of the incompatible paths. -/
private theorem conflict (ha : a ∈ U.words) (hb : b ∈ U.words)
    (bad : ¬ Compatible D a b) (r : Nat) :
    ∃ (K : List Kind) (S : Action D r K), Builds S U (.ap delta delta) (name K) := by
  induction U generalizing a b with
  | node w t ih =>
    rcases words_node.mp ha with rfl | ⟨i,u,hu,rfl⟩
    · exact (bad (fun _ _ _ => Or.inl List.nil_prefix)).elim
    rcases words_node.mp hb with rfl | ⟨j,v,hv,rfl⟩
    · exact (bad (fun _ _ _ => Or.inr List.nil_prefix)).elim
    by_cases eq : i = j
    · subst j
      have sub : ¬ Compatible D u v := by
        intro h
        obtain ⟨c,d,e⟩ := common.mp h
        apply bad
        apply common.mpr
        exact ⟨c,d,by simpa only [List.append_assoc] using e.pre (w i)⟩
      obtain ⟨K,S,g⟩ := ih i hu hv sub
      exact ⟨K,S,pass i (good _ _) (by rwa [(stable S _).1])⟩
    obtain ⟨K,S,P,p,left,right⟩ :=
      (separation D [w i ++ u] (w j ++ v) r).mpr (by simp [Free,bad])
        (name []) (endo []) (good _ _) ⟨good _ _,good _ _⟩
    refine ⟨K,S,fork eq p (route hu (S.fit _ ⟨p,good _ _⟩) ?_) (route hv (S.fit _ p) ?_)⟩
    · have e := left _ List.mem_cons_self
      rw [← S.apply_append,← S.seq_eq,Con.sub,S.seq_eq,e]
      rfl
    · rw [← S.apply_append,right]
      rfl

theorem loop (ha : a ∈ U.words) (hb : b ∈ U.words)
    (bad : ¬ Compatible D a b) (r : Nat) :
    ∃ p : Program, p.normal ∧ p.value = .ap delta delta ∧ Checks D r U p := by
  obtain ⟨K,S,p,norm,val,h⟩ := conflict ha hb bad r
  exact ⟨p,norm,val,K,S,_,h⟩

end TLCA12.Offset.Composition
