import TLCA12.NetworkLet

/-!
A return path can relay the same term without preserving its type.
Transport a typing by cut at each relay. No equality of relay types is used.
-/
namespace TLCA12.Network
open FomegaCollapse

variable {V : Type} {d : V → List V} {s v u : V} {K : List Kind} {r : Nat}

/-- Choose one input per active vertex. Following these inputs backwards
reaches the root. The root itself has an active input, closing a cycle. -/
structure Circuit (d : V → List V) where
  root : V
  live : V → Prop
  parent : V → V
  level : V → Nat
  start : live root
  link : ∀ v, live v → parent v ∈ d v ∧ live (parent v)
  down : ∀ v, live v → v ≠ root → level (parent v) < level v

private theorem shortest (h : ∃ n, Walk d s v n) :
    ∃ n, Walk d s v n ∧ ∀ i, Walk d s v i → n ≤ i := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ i, i < n ∧ Walk d s v i
    · obtain ⟨i,hi,hw⟩ := he
      exact ih i hi hw
    · exact ⟨n,hn,fun i hw => Nat.le_of_not_lt (fun hi => he ⟨i,hi,hw⟩)⟩

/-- A shortest-path tree suffices. Branches away from the cycle are harmless. -/
theorem circuit (h : ¬ Acyclic d) : Nonempty (Circuit d) := by
  classical
  obtain ⟨s,n,cycle⟩ := Classical.not_forall.mp h |>.imp fun _ e => Classical.byContradiction e
  let live (v) := ∃ k, Walk d s v k
  let level (v) := if hv : live v then Classical.choose (shortest hv) else 0
  have spec (v) (hv : live v) :
      Walk d s v (level v) ∧ ∀ i, Walk d s v i → level v ≤ i := by
    simp only [level, dite_eq_left hv]
    exact Classical.choose_spec (shortest hv)
  have select (v) : ∃ u, live v → u ∈ d v ∧ live u ∧ (v ≠ s → level u < level v) := by
    by_cases hv : live v
    · by_cases e : v = s
      · subst v
        cases cycle with
        | snoc w edge => exact ⟨_,fun _ => ⟨edge,⟨_,w⟩,fun ne => False.elim (ne rfl)⟩⟩
      · have w := (spec v hv).1
        generalize he : level v = k at w
        cases w with
        | nil => contradiction
        | @snoc u _ i p edge =>
          have hu : live u := ⟨_,p⟩
          refine ⟨u,fun _ => ⟨edge,hu,fun _ => ?_⟩⟩
          exact Nat.lt_succ_of_le ((spec u hu).2 i p)
    · exact ⟨s, fun t => False.elim (hv t)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice select
  exact ⟨⟨s,live,f,level,⟨0,.nil⟩,fun v hv => ⟨(hf v hv).1,(hf v hv).2.1⟩,
    fun v hv => (hf v hv).2.2⟩⟩

namespace Circuit
variable (c : Circuit d)

theorem propagate (P : V → Prop) (base : P c.root)
    (step : ∀ v, c.live v → v ≠ c.root → P (c.parent v) → P v)
    (v : V) (hv : c.live v) : P v := by
  by_cases e : v = c.root
  · exact e.symm ▸ base
  · exact step v hv e (propagate P base step _ (c.link v hv).2)
termination_by c.level v
decreasing_by exact c.down v hv e

variable [DecidableEq V] [DecidablePred c.live]

/-- At the root put the body b with its one free slot routed to the
chosen incoming edge. Other active vertices return just their chosen input. -/
def label (b : Tm) (v : V) : Tm :=
  if c.live v then
    (if v = c.root then b else Tm.var 0).ren (slots [c.parent v] (d v))
  else identity

theorem forward {b : Tm} (h : EndAt r (.lam b)) :
    AtOrder r d (fun v => some (c.label b v)) := by
  obtain ⟨K,A,ht⟩ := h
  let T (v) := if c.live v then A else Con.arr A A
  have ha := ht.fits.1
  refine ⟨K,T,fun v => ?_⟩
  by_cases hv : c.live v
  · have hu := c.link v hv
    have tv : T v = A := ite_eq_left hv
    have tu : T (c.parent v) = A := ite_eq_left hu.2
    refine ⟨tv.symm ▸ ha,?_⟩
    intro t e
    cases e
    rw [label, ite_eq_left hv, tv]
    have body : Ranked r ([c.parent v].map T) (if v = c.root then b else .var 0) A := by
      rw [List.map_cons,tu]
      split
      · exact ht.inv_lam
      · exact .var rfl ha
    have ready : ∀ u ∈ [c.parent v], u ∈ d v := by simpa using hu.1
    exact body.rename _ (fun i _ hi => (lookup T ready i).trans hi)
  · have tv : T v = Con.arr A A := ite_eq_right hv
    rw [Node,tv]
    refine ⟨ht.fits,?_⟩
    intro t e
    cases e
    rw [label,ite_eq_right hv]
    exact .lam (.var rfl ha) ha

/-- A relay transforms the type of any term, leaving its syntax untouched. -/
theorem transport {A B : Con K .star} {Γ : OCtx K} {b : Tm}
    (use : Ranked r [A] (.var 0) B) (h : Ranked r Γ b A) : Ranked r Γ b B := by
  have sub : ∀ (i : Nat) U, [A][i]? = some U → U.Fits r → Ranked r Γ b U := by
    intro i U hi _
    cases i with
    | zero =>
      have e : A = U := by simpa using hi
      exact e ▸ h
    | succ i => simp at hi
  exact use.cut (fun _ => b) sub

theorem backward {b : Tm} (h : AtOrder r d (fun v => some (c.label b v))) :
    EndAt r (.lam b) := by
  obtain ⟨K,T,hT⟩ := h
  have atPort (v) (hv : c.live v) :
      Ranked r [T (c.parent v)] (if v = c.root then b else .var 0) (T v) := by
    have h := (hT v).2 _ rfl
    rw [label,ite_eq_left hv] at h
    have ready : ∀ u ∈ [c.parent v], u ∈ d v := by simpa using (c.link v hv).1
    exact Ranked.unrename (slots [c.parent v] (d v)) h
      (fun i _ hi => (lookup T ready i).symm.trans hi)
  let P (v) := Ranked r [T (c.parent c.root)] b (T v)
  have first : P c.root := by simpa [P] using atPort _ c.start
  have step (v) (hv : c.live v) (ne : v ≠ c.root) (ih : P (c.parent v)) : P v := by
    have use := atPort v hv
    rw [ite_eq_right ne] at use
    exact transport use ih
  have closed := c.propagate P first step _ (c.link _ c.start).2
  exact ⟨K,_,.lam closed (hT _).1⟩

/-- The reduction is simultaneous at *all* finite orders and for any body. -/
theorem exactEnd (b : Tm) (i : Nat) :
    AtOrder i d (fun v => some (c.label b v)) ↔ EndAt i (.lam b) :=
  ⟨c.backward, c.forward⟩

end Circuit

end TLCA12.Network
