import TLCA12.WalkNormalCell

/-! Declarations obtained at single field occurrences in output
tuples suffice for the whole circuit. No inversion of a repeated
input occurrence, and no equality between its uses, is assumed. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Network Scheme Return

variable {X E V : Type} {G : Diagram V E X} {p : Layout G}
  {c : Selection p.expand} [DecidableEq p.Cell] [DecidablePred c.c.live]
  {K : List Kind} {r : Nat} {D : Alphabet X} {S : Action D r K}
  {T : p.Cell → Con K .star} {A : V → Con K .star} {B : E → Con K .star}
  {b : Tm} {m : V → Tm}

theorem recover (h : Realizes G (fun v => some (m v)) S A B)
    (clean : plug b (.var 0) = b)
    (fields : ∀ v, Ranked r ((G.slots v.1).map B) (component c b v) (T v))
    (prod : ∀ v, Ranked r (p.group T v) (pack (p.width v)) (A v)) :
    Route c b S T := by
  refine ⟨fun v => (fields v).fits,fun v hv => ?_⟩
  let e := c.edge v
  let a := p.port e.1 e.2
  have atI : ((G.slots v.1).map B)[p.slot e.1 e.2]? = some (B a) := by
    simp [List.getElem?_map,e,a,slot c hv]
  have raw := fields v
  dsimp only [component] at raw
  rw [ite_eq_left hv] at raw
  have inner := takeField atI raw
  have stable : plug (body c b v) (.var 0) = body c b v := by
    unfold body
    split
    · exact clean
    · rfl
  rw [← c.src v hv]
  exact send S _ _ (fun j => T ⟨G.src a,j⟩) (p.tag e.1 e.2) stable
    (prod (G.src a)) (h.edge a) inner

theorem extract (h : Realizes G (fun v => some (m v)) S A B)
    (clean : plug b (.var 0) = b)
    (pieces : ∀ v, ∃ F : Fin (p.width v) → Con K .star,
      (∀ j, Ranked r ((G.slots v).map B) (component c b ⟨v,j⟩) (F j)) ∧
      Ranked r (List.ofFn F) (pack (p.width v)) (A v)) :
    ∃ T, Route c b S T := by
  exact ⟨fun v => Classical.choose (pieces v.1) v.2,
    recover h clean (fun v => (Classical.choose_spec (pieces v.1)).1 v.2)
      (fun v => (Classical.choose_spec (pieces v)).2)⟩

end TLCA12.Offset.Fold.Walk
