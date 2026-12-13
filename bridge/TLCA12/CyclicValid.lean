import TLCA12.CyclicCriterion

/-! Projected prefix inequalities have a least solution whenever they
have any solution. The length argument removes circular support. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {G : Diagram V E X} {a b : X} {s y : V → List X} {t : V → Nat}

def Valid (a b : X) (G : Diagram V E X) (s : V → List X) :=
  ∀ v e, e ∈ G.slots v → Matches a b G s e ∧ block a b G s e <+: s v

theorem blockMono (a b : X) (G : Diagram V E X) (e : E)
    (h : y (G.src e) <+: s (G.src e)) :
    block a b G y e <+: block a b G s e := by
  obtain ⟨q,hq⟩ := dropMono h (watch a b (G.give e)).length
  exact ⟨q,by unfold block; rw [List.append_assoc,hq]⟩

theorem least (support : ∀ v, Grounded a b G y t v)
    (ok : Valid a b G s) (v : V) : y v <+: s v := by
  apply (measure t).wf.induction (C := fun u => y u <+: s u) v
  intro u ih
  rcases support u with emp|⟨e,he,eq|⟨lt,_,eq⟩⟩
  · rw [emp]
    exact List.nil_prefix
  · rw [eq]
    exact (List.prefix_append ..).trans (ok u e he).2
  · rw [eq]
    exact (blockMono a b G e (ih _ lt)).trans (ok u e he).2

theorem noGrowth (fin : FiniteGraph V) (ok : Valid a b G s) :
    ¬ Growing G (width a b G.give) (width a b G.take) := by
  rintro ⟨l,r,P,live,back⟩
  obtain ⟨xs,_,all⟩ := fin
  obtain ⟨N,cap⟩ := ceiling l xs
  obtain ⟨v,hv,small⟩ := leastPair live (fun v => (s v).length + N - l v) r
  obtain ⟨e,he,hp,h⟩ := back v hv
  have sz := (ok v e he).2.length_le
  rw [block,List.length_append,List.length_drop] at sz
  unfold width at h
  have := cap v (all v)
  have := cap (G.src e) (all _)
  apply small _ hp
  omega

theorem solve (fin : FiniteGraph V) (ports : FiniteGraph E) (ok : Valid a b G s) :
    ∃ y t, Solved a b G y t := by
  obtain ⟨l,t,h⟩ := (lengths G _ _ fin ports).resolve_right (noGrowth fin ok)
  obtain ⟨y,support,yes|⟨v,bad⟩⟩ := realize h
  · exact ⟨y,t,yes⟩
  exfalso
  have le := least support ok
  have bound (e : E) (he : e ∈ G.slots v) : block a b G y e <+: s v :=
    (blockMono a b G e (le _)).trans (ok v e he).2
  rcases bad with ⟨e,he,no⟩|⟨e,he,f,hf,_,_,no⟩
  · exact no (comparableLeft (ok v e he).1 (le _))
  · exact no (List.prefix_or_prefix_of_prefix (bound e he) (bound f hf))

theorem valid_iff (fin : FiniteGraph V) (ports : FiniteGraph E) :
    Schedulable D G ↔ ∀ a b, D.dep a b → ∃ s, Valid a b G s := by
  rw [Cyclic.schedule_iff fin ports]
  constructor
  · intro all a b dep
    obtain ⟨s,_,h⟩ := all a b dep
    exact ⟨s,fun v => (h v).2⟩
  · intro all a b dep
    obtain ⟨_,ok⟩ := all a b dep
    exact solve fin ports ok

end TLCA12.Offset.Cyclic
