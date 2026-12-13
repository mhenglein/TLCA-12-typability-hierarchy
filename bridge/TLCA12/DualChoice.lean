import TLCA12.DualSync

/-! Failure of synchronization is witnessed by a single wrong giving
word or two incompatible incoming blocks. A selected block always has
a usable predecessor, even after an earlier failure. -/
namespace TLCA12.Offset.Dual
open Network Scheme

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}
  {a b : X} {s : V → List X}

def Supply (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  s v = [] ∨ ∃ e ∈ G.slots v, Matches a b G s e ∧ s v = block a b G s e

def Longest (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  Supply a b G s v ∧ ∀ e ∈ G.slots v, Matches a b G s e →
    (block a b G s e).length ≤ (s v).length

private theorem pick (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :
    ∃ z, ∀ t : V → List X, t v = z →
      (∀ e ∈ G.slots v, t (G.src e) = s (G.src e)) → Longest a b G t v := by
  classical
  let es := (G.slots v).filter (fun e => decide (Matches a b G s e))
  have mem (t : V → List X) (keep : ∀ e ∈ G.slots v, t (G.src e) = s (G.src e)) (e : E) :
      e ∈ es ↔ e ∈ G.slots v ∧ Matches a b G t e := by
    simp only [es,List.mem_filter]
    apply and_congr_right
    intro he
    rw [decide_eq_true_eq]
    unfold Matches
    rw [keep e he]
  by_cases empty : es = []
  · refine ⟨[],fun t eq keep => ⟨.inl eq,?_⟩⟩
    intro e he ok
    have h := (mem t keep e).mpr ⟨he,ok⟩
    simp [empty] at h
  let m := es.maxOn (fun i => (block a b G s i).length) empty
  have hm : m ∈ es := List.maxOn_mem
  refine ⟨block a b G s m,fun t eq keep => ?_⟩
  obtain ⟨hs,ok⟩ := (mem t keep m).mp hm
  have agree (e : E) (he : e ∈ G.slots v) : block a b G t e = block a b G s e := by
    unfold block
    rw [keep e he]
  refine ⟨.inr ⟨m,hs,ok,eq.trans (agree m hs).symm⟩,fun e he good => ?_⟩
  rw [agree e he,eq]
  exact List.le_apply_maxOn_of_mem (f := fun i => (block a b G s i).length)
    ((mem t keep e).mpr ⟨he,good⟩)

private theorem extend {past todo : List V} (plan : Plan G.d past todo) (s : V → List X) :
    ∃ t : V → List X, (∀ u ∈ past, t u = s u) ∧ ∀ v ∈ todo, Longest a b G t v := by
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

def Conflict (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  (∃ e ∈ G.slots v, ¬ Matches a b G s e) ∨
    ∃ e ∈ G.slots v, ∃ f ∈ G.slots v, Matches a b G s e ∧ Matches a b G s f ∧
      ¬ Comparable (block a b G s e) (block a b G s f)

theorem ready {v : V} (m : Longest a b G s v) (ok : ¬ Conflict a b G s v) :
    Ready a b G s v := by
  classical
  constructor
  · rcases m.1 with empty|⟨e,he,_,eq⟩
    · exact .inl empty
    · exact .inr ⟨e,he,eq⟩
  intro e he
  have good : Matches a b G s e := by
    exact Classical.byContradiction fun h => ok (.inl ⟨e,he,h⟩)
  refine ⟨good,?_⟩
  have le := m.2 e he good
  rcases m.1 with empty|⟨f,hf,h,eq⟩
  · rw [empty] at le
    have en := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    rw [en]
    exact List.nil_prefix
  · have cp : Comparable (block a b G s e) (block a b G s f) :=
      Classical.byContradiction fun hn => ok (.inr ⟨e,he,f,hf,good,h,hn⟩)
    rw [← eq] at cp
    rcases cp with p|p
    · exact p
    · exact List.prefix_of_prefix_length_le (List.prefix_refl _) p le

theorem longest (fin : FiniteGraph V) (ac : Acyclic G.d) (a b : X) :
    ∃ s, ∀ v, Longest a b G s v := by
  obtain ⟨xs,plan,all⟩ := schedule fin ac
  obtain ⟨s,_,done⟩ := extend (a := a) (b := b) (G := G) plan (fun _ => [])
  exact ⟨s,fun v => done v (all v)⟩

theorem obstruction (fin : FiniteGraph V) (ac : Acyclic G.d) (bad : ¬ Projected D G) :
    ∃ a b s v, D.dep a b ∧ (∀ u, Supply a b G s u) ∧ Conflict a b G s v := by
  classical
  apply Classical.byContradiction
  intro h
  apply bad
  intro a b dep
  obtain ⟨s,done⟩ := longest fin ac a b
  refine ⟨s,fun v => ready (done v) ?_⟩
  exact fun c => h ⟨a,b,s,v,dep,fun u => (done u).1,c⟩

end TLCA12.Offset.Dual
