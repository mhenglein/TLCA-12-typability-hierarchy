import TLCA12.WalkNormalRoute
import TLCA12.WalkNormalSyntax
import TLCA12.FoldProgram

/-! Each active copy reads one projection in neutral position.
Different copies may choose different slots of the same vertex. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Network Scheme Return

variable {X E V : Type} {G : Diagram V E X} {p : Layout G}
  (c : Selection p.expand) [DecidableEq p.Cell] [DecidablePred c.c.live]

def component (b : Tm) (v : p.Cell) : Tm :=
  let e := c.edge v
  if c.c.live v then plug (body c b v) (p.readAt e.1 e.2) else identity

theorem normal {b : Tm} (hb : b.Normal) (v : p.Cell) :
    (component c b v).Normal := by
  unfold component
  dsimp only
  split
  · apply plug_normal
    unfold body
    split
    · exact hb
    · trivial
  · trivial

omit [DecidableEq p.Cell] [DecidablePred c.c.live] in
theorem owner {v : p.Cell} (hv : c.c.live v) : (c.edge v).1 = v.1 := by
  have mem := List.mem_of_getElem? (c.get v hv)
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
  rw [← eq]

omit [DecidableEq p.Cell] [DecidablePred c.c.live] in
theorem slot {v : p.Cell} (hv : c.c.live v) :
    (G.slots v.1)[p.slot (c.edge v).1 (c.edge v).2]? =
      some (p.port (c.edge v).1 (c.edge v).2) := by
  rw [← owner c hv]
  exact p.get _ _

variable {K : List Kind} {r : Nat} {b : Tm} {T : Con K .star}

def types (T : Con K .star) (v : p.Cell) : Con K .star :=
  if c.c.live v then T else .arr T T

omit [DecidableEq p.Cell] in
theorem fits (ok : T.Fits r) (v : p.Cell) : (types c T v).Fits r := by
  unfold types
  split
  · exact ok
  · exact ⟨ok,ok⟩

omit [DecidableEq p.Cell] in
theorem block (ok : T.Fits r) (v : V) : ∀ P ∈ p.group (types c T) v, P.Fits r := by
  intro P hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  exact fits c ok _

def outer (T : Con K .star) (v : V) := packTy (p.group (types c T) v)

theorem upper (h : Ranked r [] (.lam b) (.arr T T)) (v : p.Cell) :
    Ranked r ((G.d v.1).map (outer c T)) (component c b v) (types c T v) := by
  have fit := h.fits.1
  dsimp only [component,types]
  split
  next hv =>
    have hb : Ranked r [T] (body c b v) T := by
      unfold body
      split
      · exact h.inv_lam
      · exact .var rfl fit
    apply supply hb
    let e := c.edge v
    let u := G.src (p.port e.1 e.2)
    have same : types c T (p.source e.1 e.2) = T := by
      change types c T (p.expand.src (c.edge v)) = T
      rw [c.src v hv]
      exact ite_eq_left (c.c.link _ hv).2
    have atI : (p.group (types c T) u)[(p.tag e.1 e.2).val]? = some T :=
      (Fold.get (fun j => types c T ⟨u,j⟩) (p.tag e.1 e.2)).trans (congrArg some same)
    apply project_typed (block c fit u) atI
    exact .var (by simp [Diagram.d,List.getElem?_map,slot c hv,outer,u,e]) (pack_fits (block c fit u))
  next => exact .lam (.var rfl fit) fit

end TLCA12.Offset.Fold.Walk
