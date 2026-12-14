import TLCA12.PaletteGraph
import TLCA12.PaletteCompiler

/-! Place all users of any one receiving declaration in a common
group. A group has a row of all the input fields and a row of outputs.
Fields for other groups are ignored. One spare field handles external
definitions, including when a table has no real entries. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Adapter Fold

variable {V E X C : Type} {G : Diagram V E X} {b r : Nat}
  {D : Alphabet X} {p : V → Option Tm}

structure Groups (G : Diagram V E X) (b : Nat) where
  block : V → Fin b
  owner : E → Fin b
  shared : ∀ v e, e ∈ G.slots v → owner e = block v

namespace Groups

variable (a : Groups G b) (l : Codes G C) (vs : Table V) (es : Table E)

def part (a : Groups G b) (p : V → Option Tm) (g : Fin b) (v : V) :=
  if a.block v = g then p v else none

def rows (p : V → Option Tm) (g : Fin b) := field G vs es (a.part p g)

def start (e : E) : Site C b := (a.block (G.src e),l.send e)
def finish (e : E) : Site C b := (a.owner e,l.recv e)

variable [DecidableEq C]

def wire : Wiring C b es.n vs.n := fun z i =>
  match es.item i with
  | none => none
  | some e =>
    if a.finish l e = z then some (a.start l e,vs.index (some (G.src e))) else none

theorem feeds {z y : Site C b} :
    y ∈ deps (a.wire l vs es) z ↔ ∃ e, a.start l e = y ∧ a.finish l e = z := by
  rw [dependency]
  constructor
  · rintro ⟨i,j,h⟩
    unfold wire at h
    cases hi : es.item i with
    | none => simp [hi] at h
    | some e =>
      rw [hi] at h
      by_cases eq : a.finish l e = z
      · simp only [eq,ite_true,Option.some.injEq,Prod.mk.injEq] at h
        exact ⟨e,h.1,eq⟩
      · simp [eq] at h
  · rintro ⟨e,rfl,rfl⟩
    exact ⟨es.index (some e),vs.index (some (G.src e)),by simp [wire,es.read]⟩

theorem forward (h : At D r G p) :
    Admits D r l.word (a.wire l vs es) (a.rows vs es p) := by
  obtain ⟨K,S,A,B,typed⟩ := h
  let U (i : Fin es.n) := input B (es.item i)
  let T (g : Fin b) (j : Fin vs.n) := output (a.part p g) A (vs.item j)
  have fit (i) : (U i).Fits r := by
    unfold U
    cases es.item i with
    | none => exact botFits
    | some e => exact typed.input e
  have ext : Ranked r (List.ofFn U) (.var (es.index none).val) (bot K) := by
    apply Ranked.var _ botFits
    simp only [Fold.get,U,es.read,input]
  refine ⟨K,S,fun _ => U,T,fun _ => fit,?_,?_⟩
  · intro g j
    unfold T rows field
    cases vs.item j with
    | none => exact ext
    | some v =>
      cases eq : a.part p g v with
      | none => simpa only [output,eq] using ext
      | some t =>
        have defn : p v = some t := by
          unfold part at eq
          split at eq
          · exact eq
          · contradiction
        simp only [output,eq]
        apply (typed.term v t defn).rename (slot G es v)
        intro i R hi
        rw [Adapter.lookup]
        simp only [U,es.read,input]
        exact hi
  · intro z i y j step
    unfold wire at step
    cases hi : es.item i with
    | none => simp [hi] at step
    | some e =>
      rw [hi] at step
      by_cases eq : a.finish l e = z
      · subst z
        simp only [ite_true,Option.some.injEq,Prod.mk.injEq] at step
        obtain ⟨rfl,rfl⟩ := step
        simp only [T,U,start,finish,vs.read,hi,input,output,part,ite_true]
        cases defn : p (G.src e) with
        | none => exact supply (S.fit _ (typed.input e)) S _
        | some t => simpa only [l.give,l.take] using typed.edge e
      · simp [eq] at step

theorem backward (h : Admits D r l.word (a.wire l vs es) (a.rows vs es p)) :
    At D r G p := by
  obtain ⟨K,S,U,T,fit,typed,edge⟩ := h
  let A (v : V) := T (a.block v) (vs.index (some v))
  let B (e : E) := U (a.owner e) (es.index (some e))
  refine ⟨K,S,A,B,fun v => (typed _ _).fits,fun e => fit _ _,?_,?_⟩
  · intro v t eq
    have h := (field_iff G vs es (a.part p (a.block v))
      (v := v) (t := t) (by simp [part,eq])).mp (typed (a.block v) (vs.index (some v)))
    have same : (G.slots v).map B =
        (G.slots v).map (fun e => U (a.block v) (es.index (some e))) :=
      List.map_congr_left (fun e he => by unfold B; rw [a.shared v e he])
    rw [same]
    exact h
  · intro e
    rw [l.give,l.take]
    exact edge (a.finish l e) (es.index (some e)) (a.start l e)
      (vs.index (some (G.src e))) (by simp [wire,es.read])

end Groups
end TLCA12.Offset.Palette
