import TLCA12.PaletteCriterion

/-! Acyclicity after grouping is sufficient but not necessary.
Sharing an earlier input can force two consumers into the same group,
creating an artificial loop even with one color. -/
namespace TLCA12.Offset.Palette.Shared
open Scheme Network Adapter

def fork : Diagram (Option Bool) Bool Bool where
  slots
    | none => []
    | some false => [false]
    | some true => [false,true]
  src
    | false => none
    | true => some false
  give _ := [false]
  take _ := [false]

def code : Codes fork Unit :=
  ⟨fun _ => [false],fun _ => (),fun _ => (),fun _ => rfl,fun _ => rfl⟩

theorem separated : code.Separate Return.allDep := fun _ _ _ => Subsingleton.elim ..

theorem acyclic : Acyclic fork.d := by
  let height : Option Bool → Nat
    | none => 0
    | some false => 1
    | some true => 2
  have rise (x y) (e : x ∈ fork.d y) : height x < height y := by
    match y with
    | none => simp [Diagram.d,fork] at e
    | some false =>
      have hx : x = none := by simpa [Diagram.d,fork] using e
      subst x
      exact Nat.zero_lt_succ _
    | some true =>
      have hx : x = none ∨ x = some false := by simpa [Diagram.d,fork] using e
      rcases hx with rfl | rfl <;> simp [height]
  have bound {x y n} (h : Walk fork.d x y n) : height x + n ≤ height y := by
    induction h with
    | nil => exact Nat.le_refl _
    | snoc _ e ih => have step := rise _ _ e; omega
  rintro v ⟨n,w⟩
  have := bound w
  omega

theorem down (r : Nat) (hr : 1 ≤ r) :
    Lowers (fun i => At Return.allDep i fork) r := by
  have fin : FiniteGraph (Option Bool) :=
    ⟨[none,some false,some true],by decide,by rintro (_|(_|_)) <;> simp⟩
  have ports : FiniteGraph Bool := ⟨[false,true],by decide,by rintro (_|_) <;> simp⟩
  exact Adapter.lower fin ports (u := [false]) (v := [false])
    ⟨fun _ => rfl,fun _ => rfl⟩ hr (.inl acyclic)

theorem original : Acyclic code.graph :=
  necessary (l := code)
    ⟨[none,some false,some true],by decide,by rintro (_|(_|_)) <;> simp⟩
    ⟨[false,true],by decide,by rintro (_|_) <;> simp⟩
    (D := Return.allDep) (r := 1)
    (fun t _ => down 1 (Nat.le_refl _) (fun v => some (t v)))

theorem artificial {b : Nat} (a : Groups fork b) (vs : Table (Option Bool))
    (es : Table Bool) : ¬ Acyclic (deps (a.wire code vs es)) := by
  have h₁ := a.shared (some false) false (by decide)
  have h₂ := a.shared (some true) false (by decide)
  have h₃ := a.shared (some true) true (by decide)
  have eq : a.finish code true = a.start code true :=
    Prod.ext ((h₃.trans h₂.symm).trans h₁) rfl
  intro ac
  exact ac _ ⟨0,.snoc .nil ((a.feeds code vs es).mpr ⟨true,rfl,eq⟩)⟩

end TLCA12.Offset.Palette.Shared
