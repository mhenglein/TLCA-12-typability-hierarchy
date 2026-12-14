import TLCA12.FacesCriterion

/-! Two vertices, a shared port and an actual feedback loop.
All groupings fail. Distinguishing two incompatible words suffices. -/
namespace TLCA12.Offset.Faces.Fork
open Scheme Network Palette Fold Adapter

variable {X : Type} {D : Alphabet X} {u v : List X}

def diagram (u v : List X) : Diagram Bool Bool X where
  slots
    | false => [false]
    | true => [false,true]
  src := Bool.not
  give b := if b then v else u
  take _ := v

def code (u v : List X) : Codes (diagram u v) Bool :=
  ⟨fun b => if b then v else u, id, fun _ => true, fun _ => rfl, fun _ => rfl⟩

theorem cyclic (u v : List X) : ¬ Acyclic (diagram u v).d := by
  intro ac
  exact ac true ⟨0,.snoc .nil List.mem_cons_self⟩

theorem grouping {b : Nat} (a : Groups (diagram u v) b) (vs es : Table Bool) :
    ¬ Acyclic (deps (a.wire (code u v) vs es)) := by
  have h₁ := a.shared false false List.mem_cons_self
  have h₂ := a.shared true false List.mem_cons_self
  have h₃ := a.shared true true (List.mem_cons_of_mem _ List.mem_cons_self)
  have eq : a.finish (code u v) true = a.start (code u v) true :=
    Prod.ext ((h₃.trans h₂.symm).trans h₁) rfl
  intro ac
  exact ac _ ⟨0,.snoc .nil ((a.feeds (code u v) vs es).mpr ⟨true,rfl,eq⟩)⟩

theorem acyclic (u v : List X) : Acyclic (code u v).graph := by
  let level (z : Bool × Bool) : Nat := if z.2 then if z.1 then 2 else 1 else 0
  have rise (x y) (h : x ∈ (code u v).graph y) : level x < level y := by
    obtain ⟨e,mem,eq,rfl⟩ := (code u v).step.mp h
    rcases y with ⟨a,c⟩
    change true = c at eq
    subst c
    cases a <;> cases e <;> simp [diagram] at mem <;> simp [level,diagram,code]
  have bound {x y n} (h : Walk (code u v).graph x y n) : level x + n ≤ level y := by
    induction h with
    | nil => exact Nat.le_refl _
    | snoc _ e ih => have step := rise _ _ e; omega
  rintro z ⟨n,w⟩
  have := bound w
  omega

private theorem finite : FiniteGraph Bool :=
  ⟨[false,true],by decide,by rintro (_|_) <;> simp⟩

variable [DecidableEq X]

theorem separated (h : ¬ Compatible D u v) : (code u v).Separate D := by
  rintro (_|_) (_|_) ok
  · rfl
  · exact False.elim (h ok)
  · exact False.elim (h (fun a b hab => Or.symm (ok a b hab)))
  · rfl

theorem long (h : Compatible D u v) : LongPath.Long D (diagram u v) := by
  let tour : Tour (diagram u v) :=
    ⟨0,fun _ => true,fun _ => false,fun _ => 0,fun _ _ => rfl,fun _ _ => rfl⟩
  apply LongPath.fromTour tour
  apply Return.twice_iff.mpr
  refine ⟨u,v,?_,h⟩
  intro s t
  change (∃ z, Return.Replace D u v s z ∧ Same D z t) ↔ _
  constructor
  · rintro ⟨_,⟨w,hs,hz⟩,ht⟩
    exact ⟨w,hs,ht.symm.trans hz⟩
  · exact fun e => ⟨_,e,.refl _⟩

theorem exactCriterion {r : Nat} (hr : 1 ≤ r) :
    Lowers (fun i => At D i (diagram u v)) r ↔ ¬ Compatible D u v := by
  constructor
  · intro down h
    exact LongPath.obstruct finite finite (long h) (maximal D _) r
      (fun t _ => down (fun v => some (t v)))
  · exact fun h => Faces.lower finite finite finite (separated h) (acyclic u v) hr

end TLCA12.Offset.Faces.Fork
