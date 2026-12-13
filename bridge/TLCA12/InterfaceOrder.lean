import TLCA12.NetworkLet

/-!
A local criterion for simultaneous solutions. A possible declaration is
a tree. Every exposed implementation must support every possible result
tree, choosing requirements on its inputs. Each set of possibilities must
admit pairwise common refinements by same-term specialization.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {V : Type} {d : V → List V} {p : V → Option Tm} {C : V → Tree → Prop}
  {T U : V → Tree} {xs past todo : List V} {Γ : List Tree} {X Y Z : Tree}

def Refines (X Y : Tree) := ∀ ⦃Δ m⦄, Good Δ m X → Good Δ m Y

theorem Refines.refl (X) : Refines X X := fun _ _ h => h

theorem Refines.trans (h : Refines X Y) (g : Refines Y Z) : Refines X Z :=
  fun _ _ ht => g (h ht)

def Directed (C : V → Tree → Prop) :=
  ∀ v X Y, C v X → C v Y → ∃ Z, C v Z ∧ Refines Z X ∧ Refines Z Y

def Unique (C : V → Tree → Prop) (v : V) := ∀ X Y, C v X → C v Y → X = Y

def Needs (C : V → Tree → Prop) (xs : List V) (Γ : List Tree) :=
  ∀ (i : Nat) X, Γ[i]? = some X → ∃ v, xs[i]? = some v ∧ C v X

def Supports (C : V → Tree → Prop) (d : V → List V) (p : V → Option Tm) (v : V) :=
  ∀ t, p v = some t → ∀ X, C v X → ∃ Γ, Needs C (d v) Γ ∧ Good Γ t X

def Meets (U : V → Tree) (xs : List V) (Γ : List Tree) :=
  ∀ (i : Nat) X, Γ[i]? = some X → ∃ v, xs[i]? = some v ∧ Refines (U v) X

theorem Meets.use {m : Tm} (h : Meets U xs Γ) (ht : Good Γ m X) : Good (xs.map U) m X := by
  apply ht.mono
  intro i Y hy
  obtain ⟨v,hv,e⟩ := h i Y hy
  exact e (Good.var (by simp [hv]))

/-- Repeated slots may impose different requirements on a single vertex.
Only vertices in the past may change. An input outside it is already unique. -/
theorem collect (dir : Directed C) (need : Needs C xs Γ)
    (ready : ∀ v ∈ xs, v ∈ past ∨ Unique C v) (ok : ∀ v, C v (T v)) :
    ∃ U, (∀ v, C v (U v)) ∧ (∀ v, Refines (U v) (T v)) ∧
      (∀ v, v ∉ past → U v = T v) ∧ Meets U xs Γ := by
  classical
  induction Γ generalizing xs with
  | nil => exact ⟨T,ok,fun _ => .refl _,fun _ _ => rfl,by simp [Meets]⟩
  | cons X Γ ih =>
    obtain ⟨v,hv,cx⟩ := need 0 X rfl
    cases xs with
    | nil => contradiction
    | cons w ws =>
      have e : w = v := by simpa using hv
      subst w
      have rest : Needs C ws Γ := fun i Y h => need (i+1) Y h
      obtain ⟨U,cu,sub,fix,hm⟩ :=
        ih rest (fun u h => ready u (List.mem_cons_of_mem _ h))
      obtain ⟨Z,cz,zu,zx⟩ := dir v (U v) X (cu v) cx
      let F (w) := if w = v then Z else U w
      have cf (w) : C w (F w) := by
        unfold F
        split
        · subst w; exact cz
        · exact cu w
      have lift (w) : Refines (F w) (U w) := by
        unfold F
        split
        · subst w; exact zu
        · exact .refl _
      refine ⟨F,cf,fun w => (lift w).trans (sub w),?_,?_⟩
      · intro w h
        rcases ready v (by simp) with hn | hun
        · have ne : w ≠ v := fun e => h (e.symm ▸ hn)
          exact (ite_eq_right ne).trans (fix w h)
        · unfold F
          rw [hun _ _ cz (cu v)]
          split
          · subst w; exact fix _ h
          · exact fix _ h
      · intro i Y hy
        cases i with
        | zero =>
          have e : X = Y := by simpa using hy
          subst Y
          exact ⟨v,rfl,by simpa [F] using zx⟩
        | succ i =>
          obtain ⟨w,hw,rw'⟩ := hm i Y hy
          exact ⟨w,hw,(lift w).trans rw'⟩

theorem Plan.freshTail {g : V → List V} (plan : Network.Plan g past todo) :
    ∀ v ∈ todo, v ∉ past := by
  induction todo generalizing past with
  | nil => simp
  | cons w todo ih =>
    obtain ⟨hw,_,h⟩ := plan
    intro v hv
    rcases List.mem_cons.mp hv with rfl | he
    · exact hw
    · exact fun hp => ih h v he (List.mem_cons_of_mem _ hp)

def Solved (d : V → List V) (p : V → Option Tm) (T : V → Tree) (v : V) :=
  ∀ t, p v = some t → Good ((d v).map T) t (T v)

private theorem refineOne {v : V}
    (dir : Directed C) (support : Supports C d p v)
    (ready : ∀ u ∈ d v, u ∈ past ∨ Unique C u)
    (ok : ∀ w, C w (T w)) (fresh : v ∉ past) :
    ∃ U, (∀ w, C w (U w)) ∧ (∀ w, Refines (U w) (T w)) ∧
      (∀ w, w ∉ past → U w = T w) ∧ Solved d p U v := by
  cases e : p v with
  | none => exact ⟨T,ok,fun _ => .refl _,fun _ _ => rfl,by simp [Solved,e]⟩
  | some t =>
    obtain ⟨Γ,need,ht⟩ := support t e _ (ok v)
    obtain ⟨U,cu,sub,fix,hm⟩ := collect dir need ready ok
    refine ⟨U,cu,sub,fix,?_⟩
    intro m he
    rw [e] at he
    cases he
    rw [fix v fresh]
    exact hm.use ht

/-- Solve the consumers first. Later refinements of a declaration change
the context of every consumer, while leaving its result unchanged. -/
theorem backward {g : V → List V} (dir : Directed C)
    (localRule : ∀ v, Supports C d p v)
    (cut : ∀ v u, u ∈ d v → u ∈ g v ∨ Unique C u)
    (plan : Network.Plan g past todo) (ok : ∀ w, C w (T w)) :
    ∃ U, (∀ w, C w (U w)) ∧ ∀ v ∈ todo, Solved d p U v := by
  induction todo generalizing past with
  | nil => exact ⟨T,ok,by simp⟩
  | cons v todo ih =>
    have apart := Plan.freshTail plan
    obtain ⟨fresh,ready,next⟩ := plan
    obtain ⟨U,cu,rest⟩ := ih next
    obtain ⟨F,cf,sub,fix,here⟩ := refineOne dir (localRule v)
      (fun u hu => (cut v u hu).imp_left (ready u)) cu fresh
    refine ⟨F,cf,?_⟩
    intro w he
    have hw := apart w he
    rcases List.mem_cons.mp he with rfl | ht
    · exact here
    intro m hm
    rw [fix w hw]
    apply Meets.use _ (rest w ht m hm)
    intro i X hi
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨u,hu,rfl⟩ := hi
    exact ⟨u,hu,sub u⟩

end TLCA12.Interface
