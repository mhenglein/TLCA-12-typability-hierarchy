import TLCA12.OffsetTrail

/-!
When a finite acyclic graph has incompatible backward paths, one dependent
projection already contains a local fork.  The word at each vertex is chosen
as a longest projected incoming block.  If every local pair were comparable,
induction on a topological plan would make every path a prefix of that word.
-/
namespace TLCA12.Offset.Rejoin

open Network Scheme

variable {V E X : Type} [DecidableEq X]
  {D : Alphabet X} {G : Diagram V E X} {a b : X}

def block (a b : X) (G : Diagram V E X) (s : V → List X) (e : E) :=
  watch a b (G.take e) ++ s (G.src e)

def Maximal (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  (G.slots v = [] ∧ s v = []) ∨
    ∃ e, e ∈ G.slots v ∧ s v = block a b G s e ∧
      ∀ f, f ∈ G.slots v →
        (block a b G s f).length ≤ (s v).length

private theorem pick (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :
    ∃ z, ∀ t : V → List X, t v = z →
      (∀ e ∈ G.slots v, t (G.src e) = s (G.src e)) → Maximal a b G t v := by
  by_cases empty : G.slots v = []
  · exact ⟨[],fun _ eq _ => .inl ⟨empty,eq⟩⟩
  let m := (G.slots v).maxOn (fun i => (block a b G s i).length) empty
  have mem : m ∈ G.slots v := List.maxOn_mem
  refine ⟨block a b G s m,fun t eq keep => ?_⟩
  have agree (e : E) (he : e ∈ G.slots v) : block a b G t e = block a b G s e := by
    unfold block
    rw [keep e he]
  refine .inr ⟨m,mem,eq.trans (agree m mem).symm,fun e he => ?_⟩
  rw [agree e he,eq]
  exact List.le_apply_maxOn_of_mem (f := fun i => (block a b G s i).length) he

/-- Later choices preserve all earlier words. The head's maximality
therefore survives without a separate invariant on the processed set. -/
private theorem extend {past todo : List V} (plan : Plan G.d past todo) (s : V → List X) :
    ∃ t : V → List X, (∀ u ∈ past, t u = s u) ∧ ∀ v ∈ todo, Maximal a b G t v := by
  classical
  induction todo generalizing past s with
  | nil => exact ⟨s,by simp,by simp⟩
  | cons v todo ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    obtain ⟨z,h⟩ := pick a b G s v
    let f (u) := if u = v then z else s u
    obtain ⟨t,agree,done⟩ := ih next f
    have keep (u) (hu : u ∈ past) : t u = s u :=
      (agree _ (List.mem_cons_of_mem _ hu)).trans
        (ite_eq_right fun (e : u = v) => fresh (e ▸ hu))
    have head : t v = z := (agree v List.mem_cons_self).trans (ite_eq_left rfl)
    exact ⟨t,keep,List.forall_mem_cons.mpr
      ⟨h t head (fun e he => keep _ (ready _ (List.mem_map_of_mem he))),done⟩⟩

private theorem assignment (fin : FiniteGraph V) (ac : Acyclic G.d) :
    ∃ s : V → List X, ∀ v, Maximal a b G s v := by
  obtain ⟨xs,plan,all⟩ := Network.schedule fin ac
  obtain ⟨s,_,done⟩ := extend (a := a) (b := b) (G := G) plan (fun _ => [])
  exact ⟨s,fun v => done v (all v)⟩

private theorem path_prefix
    {s : V → List X}
    (maximal : ∀ v, Maximal a b G s v)
    (comparable :
      ∀ v e f, e ∈ G.slots v → f ∈ G.slots v →
        Comparable (block a b G s e) (block a b G s f)) :
    ∀ {v w}, Trail G v w → watch a b w <+: s v := by
  intro v w path
  induction path with
  | stop =>
      exact List.nil_prefix
  | @step e v u he path ih =>
      rcases maximal v with empty | ⟨m, hm, sm, longest⟩
      · simp [empty.1] at he
      · have hlen :
            (block a b G s e).length ≤ (block a b G s m).length :=
          by
            have h := longest e he
            rw [sm] at h
            exact h
        have cmp := comparable v e m he hm
        have edge_prefix : block a b G s e <+: block a b G s m := by
          rcases cmp with h | h
          · exact h
          · exact List.prefix_of_prefix_length_le
              (List.prefix_refl _) h hlen
        have tail_prefix :
            watch a b (G.take e) ++ watch a b u <+:
              block a b G s e := by
          rcases ih with ⟨tail, eq⟩
          refine ⟨tail, ?_⟩
          simp only [block, List.append_assoc]
          rw [eq]
        have all_prefix := tail_prefix.trans edge_prefix
        rw [sm]
        simpa only [block, watch, List.filter_append] using all_prefix

theorem fork
    (fin : FiniteGraph V) (ac : Acyclic G.d)
    (bad : ¬ CompatibleTrails D G) :
    ∃ (a b : X) (s : V → List X) (v : V) (e f : E),
      D.dep a b ∧
      (∀ u, s u = [] ∨
        ∃ i ∈ G.slots u, s u = watch a b (G.take i) ++ s (G.src i)) ∧
      e ∈ G.slots v ∧ f ∈ G.slots v ∧
        ¬ Comparable
          (watch a b (G.take e) ++ s (G.src e))
          (watch a b (G.take f) ++ s (G.src f)) := by
  classical
  have bad_paths :
      ∃ v u w, Trail G v u ∧ Trail G v w ∧ ¬ Compatible D u w := by
    apply Classical.byContradiction
    intro h
    apply bad
    exact fun v u w hu hw =>
      Classical.byContradiction (fun hnot =>
        h ⟨v, u, w, hu, hw, hnot⟩)
  obtain ⟨v, u, w, hu, hw, bad_words⟩ := bad_paths
  have bad_projection :
      ∃ a b, D.dep a b ∧
        ¬ Comparable (watch a b u) (watch a b w) := by
    apply Classical.byContradiction
    intro h
    apply bad_words
    exact fun c d dep =>
      Classical.byContradiction (fun hnot =>
        h ⟨c, d, dep, hnot⟩)
  obtain ⟨a, b, dep, bad_projection⟩ := bad_projection
  obtain ⟨s, maximal⟩ := assignment (a := a) (b := b) fin ac
  apply Classical.byContradiction
  intro no_fork
  have comparable :
      ∀ v e f, e ∈ G.slots v → f ∈ G.slots v →
        Comparable (block a b G s e) (block a b G s f) := by
    intro v e f he hf
    apply Classical.byContradiction
    intro hnot
    apply no_fork
    refine ⟨a, b, s, v, e, f, dep, ?_, he, hf, ?_⟩
    · intro q
      rcases maximal q with empty | ⟨i, hi, eq, _⟩
      · exact Or.inl empty.2
      · exact Or.inr ⟨i, hi, eq⟩
    · simpa only [block] using hnot
  have pu := path_prefix maximal comparable hu
  have pw := path_prefix maximal comparable hw
  exact bad_projection (List.prefix_or_prefix_of_prefix pu pw)

end TLCA12.Offset.Rejoin
