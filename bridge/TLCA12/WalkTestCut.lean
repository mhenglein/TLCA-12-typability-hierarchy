import TLCA12.WalkTestShape

/-! A feasible history exposes the self-application abstraction in the
chosen entry. No product type or restricted form of variable use is needed. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Fold
variable [DecidableEq E] {ps ms : List (List E)} {S : Action D r K}
  {A : V → Con K .star} {B : E → Con K .star}

def put (i : Nat) (x : Tm) (k : Nat) : Tm :=
  if k = i then x else .var 0

private theorem fill {T : Con K .star} (fit : T.Fits r) :
    Ranked r [bot K] (.var 0) T := .inst T (.var rfl botFits) fit

private theorem insert (h : Realizes G (labels G ps ms) S A B)
    (he : e ∈ G.slots v) (q : List X) {x : Tm}
    (arg : Ranked r [bot K] x (S.run (G.give e ++ q) (A (G.src e)))) :
    Ranked r [bot K] ((program G ps ms v).sub (put ((G.slots v).idxOf e) x))
      (S.run (G.take e ++ q) (A v)) := by
  have use := act (h.edge e) S q
  rw [← S.apply_append,← S.apply_append] at use
  have ready : Ranked r [bot K] x (S.run (G.take e ++ q) (B e)) := by
    apply use.cut (fun _ => x)
    intro k U look _
    cases k with
    | zero => cases look; exact arg
    | succ k => simp at look
  have term := (h.term v _ rfl).sub (S.seq (G.take e ++ q)) (S.bound _)
  rw [S.seq_eq] at term
  apply term.cut
  intro k U look fit
  unfold put
  split
  · rename_i eq
    subst k
    simp only [List.getElem?_map,position he,Option.map_some,S.seq_eq,Option.some.injEq] at look
    exact look ▸ ready
  · exact fill fit

theorem reveal (hp : p ∈ ps) (l : live G v (e::p)) (ms : List (List E)) (σ : Nat → Tm) :
    Steps ((entry G ps v (e::p)).sub
      (put ((G.slots v).idxOf e) ((program G ps ms (G.src e)).sub σ)))
        ((entry G ps (G.src e) p).sub σ) := by
  rw [entry,ite_eq_left l,getSub]
  simp only [Cyclic.right,Tm.sub,put,ite_true]
  rw [program,Cyclic.tripleCut]
  exact (getSteps _ (Cyclic.rightSteps ..)).trans (readRow (position hp) _ _)

theorem expose (h : Realizes G (labels G ps ms) S A B) (c : Covers ps ms)
    (hp : p ∈ ps) (l : live G v p) (end' : ends D G p t) :
    ∃ σ, Ranked r [bot K] ((program G ps ms v).sub σ) (S.run t (A v)) ∧
      Steps ((entry G ps v p).sub σ) Fan.delta := by
  induction p generalizing v t with
  | nil =>
    have term := (h.term v _ rfl).sub (S.seq t) (S.bound _)
    rw [S.seq_eq] at term
    exact ⟨fun _ => .var 0,term.cut _ (fun _ _ _ fit => fill fit),.refl _⟩
  | cons e p ih =>
    have parts : e ∈ G.slots v ∧ live G (G.src e) p := by simpa only
      [live,Bool.and_eq_true,decide_eq_true_eq] using l
    obtain ⟨m,first,q,hg,ht⟩ := extend.mp end'
    obtain ⟨σ,prev,bad⟩ := ih (c.tail hp) parts.2 first
    have arg := prev.conv (S.congr hg _) (S.fit _ (h.out _))
    have next := insert h parts.1 q arg
    exact ⟨_,next.conv (S.congr ht.symm _) (S.fit _ (h.out _)),
      (reveal (c.tail hp) l ms σ).trans bad⟩

end TLCA12.Offset.WalkTest
