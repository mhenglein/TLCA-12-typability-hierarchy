import TLCA12.RejoinClasses
import TLCA12.SchemeStates
import TLCA12.OffsetFan

/-! A finite substitution table. Only suffixes of the listed words need
names. The class of the empty word has a fixed closed type. -/
namespace TLCA12.Offset.Rejoin.Fork
open FomegaCollapse Scheme

variable {X : Type} {f : Fork X} {w : List X} {a : X} {r : Nat}
  {ws : List (List X)}

def suffixes : List X → List (List X)
  | [] => [[]]
  | a::u => (a::u) :: suffixes u

theorem suffix_mem {p : List X} (h : w <:+ p) : w ∈ suffixes p := by
  obtain ⟨s,rfl⟩ := h
  induction s with
  | nil => cases w <;> simp [suffixes]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

def Known (ws : List (List X)) (w : List X) := ∃ p ∈ ws, w <:+ p

theorem Known.tail (h : Known ws (a::w)) : Known ws w := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp,(List.tail_suffix _).trans e⟩

def keys (f : Fork X) (ws : List (List X)) := (ws.flatMap suffixes).map f.Linked

theorem listed (h : Known ws w) : f.Linked w ∈ f.keys ws := by
  obtain ⟨p,hp,e⟩ := h
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨p,hp,suffix_mem e⟩)

private theorem bound (f : Fork X) (xs : List (List X)) :
    ∃ n, ∀ u ∈ xs, f.level u ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (f.level u) n,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h v e) (Nat.le_max_right _ _)

theorem ceiling (f : Fork X) (ws : List (List X)) :
    ∃ n, ∀ u, Known ws u → f.level u ≤ 2*n+1 := by
  obtain ⟨n,h⟩ := bound f (ws.flatMap suffixes)
  refine ⟨n,?_⟩
  rintro u ⟨p,hp,e⟩
  exact Nat.le_trans (h u (List.mem_flatMap.mpr ⟨p,hp,suffix_mem e⟩)) (by omega)

abbrev ctx (f : Fork X) (ws : List (List X)) := Scheme.slots (f.keys ws)

noncomputable def atom (f : Fork X) (ws : List (List X)) (q : List X → Prop) :
    Con (f.ctx ws) .star := by
  classical
  exact if q = f.Linked [] then Fan.name _
    else if h : q ∈ f.keys ws then .var (rowName (f.ctx ws) (f.keys ws) q h).choose
    else Fan.name _

theorem atomFits (q : List X → Prop) : (f.atom ws q).Fits r := by
  unfold atom
  split
  · exact Fan.good _ _
  split
  · exact Nat.zero_le _
  · exact Fan.good _ _

theorem root (f : Fork X) (ws : List (List X)) : f.atom ws (f.Linked []) = Fan.name _ := by
  simp [atom]

theorem lookup (h : Known ws (a::w)) (out : (List X → Prop) → Con (f.ctx ws) .star) :
    (f.atom ws (f.Linked (a::w))).sub (row out (f.keys ws)) = out (f.Linked (a::w)) := by
  have e : f.Linked (a::w) ≠ f.Linked [] := by
    intro e
    cases (empty (fromClass e)).mpr rfl
  rw [atom,ite_eq_right e,dite_eq_left (listed (f := f) h)]
  exact (rowName (f.ctx ws) (f.keys ws) _ (listed h)).choose_spec out

/-- Pick any representative with the specified first letter. Every
such choice gives exactly the same class and number of arrows. -/
noncomputable def next (f : Fork X) (a : X) (q : List X → Prop) : Nat × (List X → Prop) := by
  classical
  exact if h : ∃ w, f.Linked (a::w) = q then
    (f.level (a::h.choose) - f.level h.choose,f.Linked h.choose)
  else (0,f.Linked [])

theorem next_eq (f : Fork X) (a : X) (w : List X) :
    f.next a (f.Linked (a::w)) = (f.level (a::w) - f.level w,f.Linked w) := by
  have h : ∃ u, f.Linked (a::u) = f.Linked (a::w) := ⟨w,rfl⟩
  rw [next,dite_eq_left h]
  have e := tails h.choose_spec
  exact Prod.ext e.2 e.1

end TLCA12.Offset.Rejoin.Fork
