import TLCA12.AperiodicFinite
import TLCA12.AperiodicEscape
import TLCA12.AperiodicSearch

/-! SMART in absolute coordinates. The vertex records orientation
(true means right), mode (true means P) and scanned symbol.
Thus the pairs (true,true), (false,true), (true,false), (false,false)
encode p, q, d, b respectively in Figure 1 of Cassaigne, Ollinger
and Torres-Avilés. -/
namespace TLCA12.Offset.Aperiodic.Smart
open Sym Scheme Return LongPath Fold

abbrev Vertex := Bool × Bool × Sym
abbrev Point := Config Vertex Sym

def direction : Vertex → Bool
  | (d,true,z) | (d,true,o) => d
  | (d,_,_) => !d

def mark : Vertex → Sym
  | (_,true,z) => t
  | (_,true,_) => z
  | (_,false,z) => o
  | (_,false,s) => s

def mode : Vertex → Bool
  | (_,true,t) | (_,false,o) | (_,false,t) => true
  | _ => false

def smart : Machine Vertex Sym where
  move := direction
  write := mark
  next v a := (direction v,mode v,a)

def frame (d m : Bool) (x : Str) (s : Sym) (y : Str) : Point :=
  ((d,m,s),fun b => if b = d then y else x)

def Seen (l : List Point) (m : Bool) (x : Str) (s : Sym) (y : Str) :=
  ∃ d, frame d m x s y ∈ l

theorem unframe (p : Point) :
    ∃ d m x s y, p = frame d m x s y := by
  obtain ⟨⟨d,m,s⟩,w⟩ := p
  refine ⟨d,m,w (!d),s,w d,?_⟩
  refine Prod.ext rfl ?_
  funext a
  cases d <;> cases a <;> rfl

private theorem put_eq (s : Sym) (x : Str) : put s x = push s x := by
  funext i; cases i <;> rfl

private theorem pop_eq (a : Sym) (x : Str) : (fun i => push a x (i+1)) = x := rfl

private theorem transport {l : List Point} {p q : Point} (h : p ∈ l) (e : q = p) : q ∈ l := e.symm ▸ h

def close (l : List Point) (step : ∀ p ∈ l, smart.step p ∈ l) : Closed where
  P := Seen l true
  D := Seen l false
  d0 := by
    rintro a x y ⟨d,h⟩
    refine ⟨!d,?_⟩
    apply transport (step _ h)
    apply Prod.ext
    · cases d <;> rfl
    · funext i; cases d <;> cases i <;> simp [frame,smart,Machine.step,direction,mark,put_eq,pop_eq]
  dp := by
    rintro s a x y ne ⟨d,h⟩
    refine ⟨!d,?_⟩
    apply transport (step _ h)
    apply Prod.ext
    · cases s <;> cases d <;> first | rfl | contradiction
    · funext i; cases s <;> cases d <;> cases i <;>
        first | contradiction | simp [frame,smart,Machine.step,direction,mark,put_eq,pop_eq]
  p0 := by
    rintro a x y ⟨d,h⟩
    refine ⟨d,?_⟩
    apply transport (step _ h)
    apply Prod.ext
    · cases d <;> rfl
    · funext i; cases d <;> cases i <;> simp [frame,smart,Machine.step,direction,mark,put_eq,pop_eq]
  p1 := by
    rintro a x y ⟨d,h⟩
    refine ⟨d,?_⟩
    apply transport (step _ h)
    apply Prod.ext
    · cases d <;> rfl
    · funext i; cases d <;> cases i <;> simp [frame,smart,Machine.step,direction,mark,put_eq,pop_eq]
  p2 := by
    rintro a x y ⟨d,h⟩
    refine ⟨!d,?_⟩
    apply transport (step _ h)
    apply Prod.ext
    · cases d <;> rfl
    · funext i; cases d <;> cases i <;> simp [frame,smart,Machine.step,direction,mark,put_eq,pop_eq]

theorem no_period : ¬ smart.Periodic := by
  intro p
  obtain ⟨l,ne,h⟩ := smart.orbit p
  let C := close l h
  have seen : ∀ x y, C.P x z y → y ∈ l.map (fun q => q.2 q.1.1) := by
    rintro x y ⟨d,m⟩
    exact List.mem_map.mpr ⟨_,m,by simp [frame]⟩
  obtain ⟨B,b⟩ := finite_bound C _ seen
  obtain ⟨q,k⟩ := List.exists_mem_of_ne_nil l ne
  obtain ⟨d,m,x,s,y,rfl⟩ := unframe q
  cases m with
  | true => exact escape (s := s) (x := x) (y := y) (searches C) b (.inl ⟨d,k⟩)
  | false => exact escape (s := s) (x := x) (y := y) (searches C) b (.inr ⟨d,k⟩)

end TLCA12.Offset.Aperiodic.Smart
