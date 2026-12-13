import TLCA12.OffsetCriterion
import TLCA12.SchemeLabels

/-!
A single unknown root supplies all the declarations and slots of
many judgments. Closed interpolation constructs the easy direction.
Each compatible pair yields an ordinary variable test in the other.
-/
namespace TLCA12.Offset
open FomegaCollapse Scheme Network

structure Paths (V E X : Type) where
  out : V → List X
  input : E → List X

variable {V E X : Type} {D : Alphabet X} {G : Diagram V E X} {L : Paths V E X}
  {r : Nat} {p : V → Option Tm}

def Paths.word (L : Paths V E X) : V ⊕ E → List X := Sum.elim L.out L.input

def Diagram.owner (G : Diagram V E X) : V ⊕ E → V := Sum.elim id G.src

def Separate [DecidableEq X] (D : Alphabet X) (G : Diagram V E X) (L : Paths V E X) :=
  ∀ x y, Compatible D (L.word x) (L.word y) → G.owner x = G.owner y

def Completes (D : Alphabet X) (G : Diagram V E X) (L : Paths V E X) :=
  ∀ e, Same D (L.out (G.src e) ++ G.give e) (L.input e ++ G.take e)

/-- Only the slot lists and the paths appear in the actual requirement. -/
def Paths.typing (D : Alphabet X) (slots : V → List E) (L : Paths V E X) :
    Requirement V := fun i p =>
  ∃ (K : List Kind) (S : Action D i K) (P : Con K .star), P.Fits i ∧
    ∀ v t, p v = some t → Ranked i ((slots v).map fun e => S.run (L.input e) P)
      t (S.run (L.out v) P)

theorem Completes.test (c : Completes D G L) (h : Paths.typing D G.slots L r p) :
    At D r G p := by
  obtain ⟨K,S,P,f,terms⟩ := h
  refine ⟨K,S,fun v => S.run (L.out v) P,fun e => S.run (L.input e) P,
    fun v => S.fit _ f,fun e => S.fit _ f,terms,?_⟩
  intro e
  rw [← S.apply_append,← S.apply_append]
  exact .conv (.var rfl (S.fit _ f)) (S.congr (c e) P) (S.fit _ f)

/-- Give every occurrence the closed label of its supplier. No demand
is made on unobserved words. -/
private theorem place [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (sep : Separate D G L) {T : V → Con [] .star} (fit : ∀ v, (T v).Fits r) :
    ∃ (K : List Kind) (S : Action D r K) (P : Con K .star), P.Fits r ∧
      ∀ x, (S.run (L.word x) P).Conv ((T (G.owner x)).ren (fromEmpty K)) := by
  obtain ⟨vs,_,hv⟩ := fin
  obtain ⟨es,_,he⟩ := ports
  let xs : List (V ⊕ E) := vs.map Sum.inl ++ es.map Sum.inr
  have cover (x) : x ∈ xs := by
    cases x with
    | inl v => exact List.mem_append_left _ (List.mem_map_of_mem (hv v))
    | inr e => exact List.mem_append_right _ (List.mem_map_of_mem (he e))
  let requests := xs.map fun x => (L.word x,T (G.owner x))
  have entry {u A} (h : (u,A) ∈ requests) :
      ∃ x, L.word x = u ∧ T (G.owner x) = A := by
    obtain ⟨x,_,eq⟩ := List.mem_map.mp h
    exact ⟨x,Prod.mk.inj eq⟩
  have all : ∀ u A, (u,A) ∈ requests → A.Fits r := by
    intro u A h
    obtain ⟨x,_,rfl⟩ := entry h
    exact fit _
  have ok : Consistent D requests := by
    intro u A hu v B hv same
    obtain ⟨x,rfl,rfl⟩ := entry hu
    obtain ⟨y,rfl,rfl⟩ := entry hv
    rw [sep x y same]
    exact .refl _
  obtain ⟨K,S,P,f,h⟩ := (interpolation D all).mpr ok
  exact ⟨K,S,P,f,fun x => h _ _ (List.mem_map_of_mem (cover x))⟩

theorem Separate.realize [DecidableEq X] (sep : Separate D G L)
    (fin : FiniteGraph V) (ports : FiniteGraph E) (src : AtOrder r G.d p) :
    Paths.typing D G.slots L r p := by
  obtain ⟨W,A,h⟩ := src
  let δ : KSub W [] := fun ⦃j⦄ _ => Con.dummy [] j
  have fd : KSub.Fits r δ := fun ⦃_⦄ _ hj => Con.dummy_fits _ hj
  obtain ⟨K,S,P,f,get⟩ := place fin ports sep (T := fun v => (A v).sub δ)
    (fun v => (h v).1.sub fd)
  refine ⟨K,S,P,f,?_⟩
  intro v t eq
  have term := (((h v).2 t eq).sub δ fd).ren (fromEmpty K)
  have target := term.conv (get (.inl v)).symm (S.fit _ f)
  rw [← Tm.sub_id t]
  apply target.cut
  intro i C index fit
  simp only [Diagram.d,List.map_map,Function.comp_def,List.getElem?_map] at index
  obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp index
  exact .conv (.var (by simp [he]) (S.fit (L.input e) f)) (get (.inr e)) fit

theorem pathBounds [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (sep : Separate D G L) (c : Completes D G L) : Between D G (Paths.typing D G.slots L) :=
  ⟨sep.realize fin ports,c.test⟩

theorem pathCriterion [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (sep : Separate D G L) (c : Completes D G L) (joint : Joint D G) (hr : 1 ≤ r) :
    Lowers (Paths.typing D G.slots L) r ↔ Acyclic G.d :=
  (pathBounds fin ports sep c).criterion fin joint hr

end TLCA12.Offset
