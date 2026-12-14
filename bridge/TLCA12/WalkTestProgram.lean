import TLCA12.WalkTestRows

/-! The program is fixed by the slots, the suppliers and the test lists.
Its check uses only nonempty paths, so no redex is present. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold

variable [DecidableEq E] {ps ms : List (List E)}

def entry (G : Diagram V E X) (ps : List (List E)) (v : V) : List E → Tm
  | [] => Fan.delta
  | e :: p =>
    if live G v (e :: p) then
      get (ps.idxOf p) (Cyclic.right (.var ((G.slots v).idxOf e)))
    else unit

def visible (G : Diagram V E X) (ms : List (List E)) (v : V) :=
  ms.filter (fun p => live G v p && !p.isEmpty)

theorem marked : p ∈ visible G ms v ↔ p ∈ ms ∧ live G v p ∧ p ≠ [] := by
  simp [visible]

def check (f : List E → Tm) : List (List E) → Tm
  | [] => unit
  | p :: qs => .ap (.ap (f p) (f p)) (check f qs)

def program (G : Diagram V E X) (ps ms : List (List E)) (v : V) :=
  Cyclic.triple unit (rows (entry G ps v) ps) (check (entry G ps v) (visible G ms v))

def labels (G : Diagram V E X) (ps ms : List (List E)) (v : V) :=
  some (program G ps ms v)

theorem sameProgram {Y : Type} (G : Diagram V E X) (a b : E → List Y) (ps ms : List (List E)) :
    labels (Diagram.mk G.slots G.src a b) ps ms = labels G ps ms := by
  let H := Diagram.mk G.slots G.src a b
  have eq : live H = live G := by
    funext v p
    induction p generalizing v with
    | nil => rfl
    | cons e p ih => rw [live,live,ih]
  have read : entry H ps = entry G ps := by
    funext v p
    cases p with
    | nil => rfl
    | cons e p => rw [entry,entry,eq]
  change labels H ps ms = _
  funext v
  simp only [labels,program,visible,eq,read]

theorem neutral (h : live G v p) (ne : p ≠ []) : Walk.Neutral (entry G ps v p) := by
  cases p with
  | nil => contradiction
  | cons e p =>
    rw [entry,ite_eq_left h]
    exact getNeutral _ ⟨by simp [Cyclic.right,Tm.Normal],by simp [Cyclic.right]⟩

theorem normal (G : Diagram V E X) (ps ms : List (List E)) (v : V) :
    (program G ps ms v).Normal := by
  have ent (p : List E) : (entry G ps v p).Normal := by
    cases p with
    | nil => simp [entry,Fan.delta,Tm.Normal]
    | cons e p =>
      by_cases h : live G v (e::p)
      · exact (neutral h (by simp)).1
      rw [entry,ite_eq_right h]
      trivial
  apply Cyclic.tripleNormal (x := unit) (by trivial) (rowNormal ent _)
  generalize hv : visible G ms v = xs
  have sub : ∀ p ∈ xs, p ∈ visible G ms v := by rw [hv]; exact fun _ h => h
  clear hv
  induction xs with
  | nil => trivial
  | cons p ps' ih =>
    obtain ⟨_,h,ne⟩ := marked.mp (sub _ List.mem_cons_self)
    have j := neutral (ps := ps) h ne
    exact ⟨⟨j.1,j.1,j.2⟩,ih (fun q hq => sub _ (List.mem_cons_of_mem _ hq)),by simp⟩

end TLCA12.Offset.WalkTest
