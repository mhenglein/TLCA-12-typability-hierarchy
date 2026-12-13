import TLCA12.FoldBind

/-! A finite list of outputs at each vertex and a finite input list.
Each new input selects one old port occurrence and one output at its
supplier. Lists may be empty, omit ports, or use one port repeatedly. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {V E X : Type} {G : Diagram V E X}

structure Layout (G : Diagram V E X) where
  width : V → Nat
  arity : V → Nat
  slot : ∀ v, Fin (arity v) → Nat
  port : ∀ v, Fin (arity v) → E
  get : ∀ v i, (G.slots v)[slot v i]? = some (port v i)
  tag : ∀ v i, Fin (width (G.src (port v i)))

namespace Layout
variable (p : Layout G)

abbrev Cell := (v : V) × Fin (p.width v)
abbrev Pin := (v : V) × Fin (p.arity v)

def source (v : V) (i : Fin (p.arity v)) : p.Cell :=
  ⟨G.src (p.port v i),p.tag v i⟩

def expand : Diagram p.Cell p.Pin X where
  slots c := List.ofFn (fun i => ⟨c.1,i⟩)
  src e := p.source e.1 e.2
  give e := G.give (p.port e.1 e.2)
  take e := G.take (p.port e.1 e.2)

end Layout

variable {K : List Kind} {Γ : OCtx K} {r n : Nat}

theorem get {α : Type} (f : Fin n → α) (i : Fin n) :
    (List.ofFn f)[i.val]? = some (f i) := by
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

theorem fields {ts : Fin n → Tm} {ps : Fin n → Con K .star}
    (h : ∀ i, Ranked r Γ (ts i) (ps i)) :
    Fields r Γ (List.ofFn ts) (List.ofFn ps) := by
  refine Fields.of_get (by simp) ?_
  intro i m P hm hp
  by_cases lt : i < n
  · have em := (get ts ⟨i,lt⟩).symm.trans hm
    have et := (get ps ⟨i,lt⟩).symm.trans hp
    rw [← Option.some.inj em,← Option.some.inj et]
    exact h _
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt lt)] at hm
    contradiction

theorem unpack {ts : Fin n → Tm} {Δ : OCtx K}
    (h : Fields r Γ (List.ofFn ts) Δ) :
    ∃ ps : Fin n → Con K .star, Δ = List.ofFn ps ∧ ∀ i, Ranked r Γ (ts i) (ps i) := by
  have eq : n = Δ.length := by simpa only [List.length_ofFn] using h.length
  subst n
  refine ⟨Δ.get,by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl,fun i => h.read (get ts i) ?_⟩
  exact List.getElem?_eq_getElem i.isLt

end TLCA12.Offset.Fold
