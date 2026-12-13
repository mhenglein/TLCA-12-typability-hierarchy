import TLCA12.ReturnPower
import TLCA12.OffsetCriterion

/-! Select an occurrence, not merely a supplier. Two slots from
one supplier may have different giving or taking words. -/
namespace TLCA12.Offset.Return
open FomegaCollapse Network Scheme

variable {X V E : Type} {G : Diagram V E X} {r : Nat} {K : List Kind}
  {D : Alphabet X} {S : Action D r K} {A : V → Con K .star}
  {B : E → Con K .star} {b : Tm}

structure Selection (G : Diagram V E X) where
  c : Circuit G.d
  edge : V → E
  slot : V → Nat
  get : ∀ v, c.live v → (G.slots v)[slot v]? = some (edge v)
  src : ∀ v, c.live v → G.src (edge v) = c.parent v

namespace Selection
variable (p : Selection G) [DecidableEq V] [DecidablePred p.c.live]

def index (v : V) : Nat → Nat
  | 0 => p.slot v
  | _+1 => (G.slots v).length

def program (b : Tm) (v : V) : Tm :=
  if p.c.live v then
    (if v = p.c.root then b else Tm.var 0).ren (p.index v)
  else identity

private theorem normRen (m : Tm) (ρ : Nat → Nat) (h : m.Normal) : (m.ren ρ).Normal := by
  induction m generalizing ρ with
  | var => trivial
  | lam m ih => exact ih _ h
  | ap x y ih jh =>
    obtain ⟨l,r,ne⟩ := h
    refine ⟨ih _ l,jh _ r,?_⟩
    cases x with
    | lam => exact False.elim (ne _ rfl)
    | var | ap => simp [Tm.ren]

theorem normal (h : b.Normal) (v : V) : (p.program b v).Normal := by
  unfold program
  split
  · apply normRen
    split
    · exact h
    · trivial
  · trivial

theorem forward (h : EndAt r (.lam b)) :
    AtOrder r G.d (fun v => some (p.program b v)) := by
  obtain ⟨K,T,ht⟩ := h
  let C (v) := if p.c.live v then T else Con.arr T T
  have fit := ht.fits.1
  refine ⟨K,C,fun v => ?_⟩
  by_cases hv : p.c.live v
  · have tv : C v = T := ite_eq_left hv
    have tu : C (G.src (p.edge v)) = T := by
      rw [p.src v hv]
      exact ite_eq_left (p.c.link v hv).2
    refine ⟨tv.symm ▸ fit,?_⟩
    intro t eq
    cases eq
    rw [program,ite_eq_left hv,tv]
    have body : Ranked r [T] (if v = p.c.root then b else .var 0) T := by
      split
      · exact ht.inv_lam
      · exact .var rfl fit
    apply body.rename
    intro i U hi
    cases i with
    | zero =>
      have e : T = U := by simpa using hi
      simp [Diagram.d,index,p.get v hv,tu,e]
    | succ i => simp at hi
  · have tv : C v = Con.arr T T := ite_eq_right hv
    rw [Node,tv]
    refine ⟨ht.fits,?_⟩
    intro t eq
    cases eq
    rw [program,ite_eq_right hv]
    exact .lam (.var rfl fit) fit

theorem read (h : Realizes G (fun v => some (p.program b v)) S A B)
    (v : V) (hv : p.c.live v) :
    Ranked r [B (p.edge v)] (if v = p.c.root then b else .var 0) (A v) := by
  have g := h.term v _ rfl
  rw [program,ite_eq_left hv] at g
  apply Ranked.unrename (p.index v) g
  intro i Y hi
  cases i with
  | zero => simpa [index,p.get v hv] using hi
  | succ i => simp [index] at hi

end Selection
end TLCA12.Offset.Return
