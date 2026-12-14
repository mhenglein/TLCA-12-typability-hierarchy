import TLCA12.SpectrumCriterion

/-! Arbitrary extra substitutions on the sending side. The receiving
words need only be prefixes of their sites, and the old sending
words must extend their sites. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Network LiftSite

variable {V E X J C : Type} {G : Diagram V E X} {D : Alphabet X} {p : V → Option Tm}
  {m : Mark G C} {t : Tags G J} {r : Nat}

def extend (G : Diagram V E X) (q : E → List X) : Diagram V E X :=
  { G with give := fun e => G.give e ++ q e }

def colorsOf (m : Mark G C) (q : E → List X) : Mark (extend G q) C := ⟨m.send,m.recv⟩

def tagsOf (t : Tags G J) (q : E → List X) : Tags (extend G q) J :=
  ⟨t.vertex,t.port,t.shared⟩

private theorem demand {j : J} {u : List X} {c : C} {q : E → List X}
    (h : (tagsOf t q).Demand (colorsOf m q) j u c) :
    ∃ a s, u = a ++ s ∧ t.Demand m j a c := by
  cases h with
  | give e => exact ⟨_,q e,rfl,.give e⟩
  | take e => exact ⟨_,[],(List.append_nil _).symm,.take e⟩

theorem consistent [DecidableEq X] (ok : t.Agrees m D) (q : E → List X) :
    (tagsOf t q).Agrees (colorsOf m q) D := by
  intro j u v c d h g compat
  obtain ⟨a,s,rfl,h'⟩ := demand h
  obtain ⟨b,z,rfl,g'⟩ := demand g
  obtain ⟨x,y,e,_⟩ := Return.join compat
  rw [List.append_assoc,List.append_assoc] at e
  exact ok h' g' (Return.overlap e)

variable [DecidableEq C] {s : V × C → List X}

theorem sched (send : ∀ e, ∃ z, Same D (G.give e) (s (G.src e,m.send e) ++ z))
    (recv : ∀ v e, e ∈ G.slots v → ∃ w, Same D (s (v,m.recv e)) (G.take e ++ w)) :
    Schedulable D m.sites := by
  refine ⟨s,?_⟩
  rintro ⟨v,c⟩ e mem
  obtain ⟨used,eq⟩ := List.mem_filter.mp mem
  have he : m.recv e = c := by simpa using eq
  subst c
  obtain ⟨z,g⟩ := send e
  obtain ⟨w,h⟩ := recv v e used
  exact ⟨w,z ++ w,h,by simpa [Mark.sites] using g.post w⟩

theorem append_iff [DecidableEq X] (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D)
    (send : ∀ e, ∃ z, Same D (G.give e) (s (G.src e,m.send e) ++ z))
    (recv : ∀ v e, e ∈ G.slots v → ∃ w, Same D (s (v,m.recv e)) (G.take e ++ w))
    (hr : 1 ≤ r) (q : E → List X) :
    At D r (extend G q) p ↔ At D r G p := by
  have plan : Schedulable D (colorsOf m q).sites := by
    refine sched (m := colorsOf m q) (s := s) ?_ recv
    intro e
    obtain ⟨z,h⟩ := send e
    exact ⟨z ++ q e,by simpa [extend,colorsOf] using h.post (q e)⟩
  exact (spectrum ports colors (consistent ok q) plan hr).trans
    (spectrum ports colors ok (sched send recv) hr).symm

/-- Consequence for a separated code. Arbitrary tails at all sending
endpoints are harmless, independently at each port and on cycles. -/
theorem separated [DecidableEq X] (ports : FiniteGraph E) (colors : FiniteGraph C)
    (l : Palette.Codes G C) (sep : l.Separate D) (hr : 1 ≤ r) (q : E → List X) :
    At D r (extend G q) p ↔ At D r G p := by
  let m : Mark G C := ⟨l.send,l.recv⟩
  let t : Tags G Unit := ⟨fun _ => (),fun _ => (),fun _ _ _ => rfl⟩
  have demandWord {j u c} (h : t.Demand m j u c) : u = l.word c := by
    cases h with
    | give e => exact l.give e
    | take e => exact l.take e
  have ok : t.Agrees m D := by
    intro j u v c d left right h
    rw [demandWord left,demandWord right] at h
    exact sep c d h
  refine append_iff (s := fun z => l.word z.2) ports colors ok ?_ ?_ hr q
  · intro e
    refine ⟨[],?_⟩
    rw [l.give,List.append_nil]
    exact .refl _
  · intro v e _
    refine ⟨[],?_⟩
    rw [l.take,List.append_nil]
    exact .refl _

end TLCA12.Offset.Spectrum
