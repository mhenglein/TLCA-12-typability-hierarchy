import TLCA12.CyclicScan

/-! A Boolean decision procedure on an enumerated finite diagram.
Only dependence between occurring letters needs to be computed.
The diagonal tests matter even if every letter commutes. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}
  {a b : X} {s : V → List X} {xs : List V}

def letters (G : Diagram V E X) (xs : List V) :=
  xs.flatMap (fun v => (G.slots v).flatMap (fun e => G.give e ++ G.take e))

private theorem project {u : List X} {a b c d : X}
    (same : ∀ x ∈ u, (x = a ∨ x = b) ↔ (x = c ∨ x = d)) :
    watch a b u = watch c d u := by
  unfold watch
  apply List.filter_congr
  intro x hx
  simp [same x hx]

private theorem restrictPair (all : ∀ u, u ∈ xs) {c d : X}
    (same : ∀ x ∈ letters G xs, (x = a ∨ x = b) ↔ (x = c ∨ x = d))
    (ok : Valid c d G s) : Valid a b G s := by
  intro v e he
  have support (x : X) (hx : x ∈ G.give e ++ G.take e) : x ∈ letters G xs :=
    List.mem_flatMap.mpr ⟨v,all v,List.mem_flatMap.mpr ⟨e,he,hx⟩⟩
  have give := project (u := G.give e) (fun x hx => same x
    (support x (List.mem_append_left _ hx)))
  have take' := project (u := G.take e) (fun x hx => same x
    (support x (List.mem_append_right _ hx)))
  unfold Matches block
  rw [give,take']
  exact ok v e he

private theorem extendPairs (all : ∀ u, u ∈ xs)
    (ok : ∀ a ∈ letters G xs, ∀ b ∈ letters G xs, D.dep a b → ∃ s, Valid a b G s) :
    ∀ a b, D.dep a b → ∃ s, Valid a b G s := by
  intro a b dep
  by_cases ha : a ∈ letters G xs
  · by_cases hb : b ∈ letters G xs
    · exact ok a ha b hb dep
    · obtain ⟨y,h⟩ := ok a ha a ha (D.same a)
      refine ⟨y,restrictPair all ?_ h⟩
      intro x hx
      have ne : x ≠ b := fun eq => hb (eq ▸ hx)
      simp [ne]
  · by_cases hb : b ∈ letters G xs
    · obtain ⟨y,h⟩ := ok b hb b hb (D.same b)
      refine ⟨y,restrictPair all ?_ h⟩
      intro x hx
      have ne : x ≠ a := fun eq => ha (eq ▸ hx)
      simp [ne]
    · refine ⟨fun _ => [],?_⟩
      intro v e he
      have emp : watch a b (G.take e) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have mem : x ∈ letters G xs := List.mem_flatMap.mpr
          ⟨v,all v,List.mem_flatMap.mpr ⟨e,he,List.mem_append_right _ hx⟩⟩
        have na : x ≠ a := fun eq => ha (eq ▸ mem)
        have nb : x ≠ b := fun eq => hb (eq ▸ mem)
        simp [na,nb]
      simp [Matches,Comparable,block,emp]

def checkPair (G : Diagram V E X) (xs : List V) (a b : X) : Bool :=
  let y := scan a b G xs.length
  xs.all fun v => (G.slots v).all fun e =>
    decide ((watch a b (G.give e) <+: y (G.src e) ∨
      y (G.src e) <+: watch a b (G.give e)) ∧ block a b G y e <+: y v)

def check (D : Alphabet X) [DecidableRel D.dep] (G : Diagram V E X) (xs : List V) : Bool :=
  let cs := letters G xs
  cs.all fun a => cs.all fun b => !decide (D.dep a b) || checkPair G xs a b

theorem checkPair_iff (all : ∀ u, u ∈ xs) :
    checkPair G xs a b = true ↔ Valid a b G (scan a b G xs.length) := by
  simp only [checkPair,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h v => h v (all v),fun h v _ => h v⟩

theorem check_iff [DecidableRel D.dep] (nodup : xs.Nodup) (all : ∀ u, u ∈ xs)
    (ports : FiniteGraph E) : check D G xs = true ↔ Schedulable D G := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    checkPair_iff all]
  constructor
  · intro h
    apply (valid_iff ⟨xs,nodup,all⟩ ports).mpr
    exact extendPairs all (fun a ha b hb dep => ⟨_,(h a ha b hb).resolve_left (fun no => no dep)⟩)
  · intro ok a _ b _
    by_cases dep : D.dep a b
    · exact .inr ((scan_iff xs nodup all ports (Nat.le_refl _)).mp ok a b dep)
    · exact .inl dep

end TLCA12.Offset.Cyclic
