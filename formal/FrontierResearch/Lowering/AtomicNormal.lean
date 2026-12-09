import FrontierResearch.Lowering.NormalSpine
import FrontierResearch.Lowering.Splice

/-! Typability of normal raw terms with fixed atomic assumptions. -/
namespace FrontierResearch.Lowering.AtomicNormal

open Problem5 Problem5.Omega SingleRedex NormalSpine

/-- A locally bound variable may be used as a function. An external
variable, whose type is fixed to an atom, cannot take a term argument. -/
def flexible (locals : Nat) : Term → Bool
  | .var i => decide (i < locals)
  | .app _ _ => true
  | .lam _ => false

/-- Structural test for a normal term. The counter increases under
each lambda, so shadowed and external indices are kept distinct. -/
def check (locals : Nat) : Term → Bool
  | .var _ => true
  | .lam b => check (locals+1) b
  | .app f u => flexible locals f && check locals f && check locals u

/-- Every declaration beyond the local prefix converts to a type variable. -/
def AtomicTail (locals : Nat) (g : List Ty) : Prop :=
  ∀ {i a}, locals ≤ i → g[i]? = some a → ∃ j, Conv a (.var j)

theorem source_check (h : HasType d g m a) (norm : redexes m = 0)
    (atoms : AtomicTail n g) : check n m = true := by
  induction h generalizing n with
  | var => rfl
  | lam _ _ ih =>
    apply ih norm
    intro i t hi look
    cases i with
    | zero => omega
    | succ i => exact atoms (by omega) look
  | @app d g f a b u hf hu ihf ihu =>
    have parts := norm
    simp only [redexes] at parts
    have head : flexible n f = true := by
      cases f with
      | lam body =>
        change 1 + redexes (.lam body) + redexes u = 0 at parts
        omega
      | app => rfl
      | var i =>
        apply decide_eq_true
        by_cases small : i < n
        · exact small
        have ge : n ≤ i := by omega
        have scope := source_scope hf
        change i + 1 ≤ g.length at scope
        have bound : i < g.length := by omega
        have look : g[i]? = some g[i] := List.getElem?_eq_getElem bound
        obtain ⟨j, atom⟩ := atoms ge look
        obtain ⟨bad,_⟩ := atomic_head (HasType.app hf hu) (.app .var) look atom
        cases bad
    simp [check, head, ihf (by omega) atoms, ihu (by omega) atoms]
  | @gen k d g m b h ih =>
    apply ih norm
    intro i a hi look
    rw [List.getElem?_map] at look
    obtain ⟨v, lv, rfl⟩ := Option.map_eq_some_iff.mp look
    obtain ⟨j, atom⟩ := atoms hi lv
    exact ⟨j+1, ConversionNormal.convRename atom Nat.succ⟩
  | inst _ _ ih => exact ih norm atoms
  | conv _ _ _ ih => exact ih norm atoms

private abbrev bot : Ty := .all .star (.var 0)
private theorem bot_kind (d : List Kind) : F1.HasKind d bot .star := .all (.var rfl)

private theorem synth (m : Term) {n : Nat} (pass : check n m = true)
    {g : List Ty} (scope : freeWidth m ≤ g.length)
    (kg : ∀ v ∈ g, F1.HasKind d v .star)
    (localTypes : ∀ i, i < n → g[i]? = some bot) :
    (∃ a, F1.HasType d g m a) ∧
    (flexible n m = true → ∀ t, F1.HasKind d t .star → F1.HasType d g m t) := by
  induction m generalizing n g with
  | var i =>
    change i + 1 ≤ g.length at scope
    have bound : i < g.length := by omega
    have look := List.getElem?_eq_getElem (l := g) bound
    exact ⟨⟨_, .var look (kg _ (List.mem_of_getElem? look))⟩, fun allow _ hk =>
      .inst (.var (localTypes i (of_decide_eq_true allow)) (bot_kind _)) hk⟩
  | lam body ih =>
    change check (n+1) body = true at pass
    have next : freeWidth body ≤ (bot :: g).length := by
      simp only [freeWidth] at scope
      simp only [List.length_cons]
      omega
    have kg' : ∀ v ∈ bot :: g, F1.HasKind d v .star := by
      intro v mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact bot_kind _
      · exact kg v old
    obtain ⟨a,h⟩ := (ih pass next kg' (by
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact localTypes i (by omega))).1
    exact ⟨⟨_,.lam (bot_kind _) h⟩, fun bad => by cases bad⟩
  | app f u ihf ihu =>
    simp only [check, Bool.and_eq_true] at pass
    obtain ⟨⟨allow,pf⟩,pu⟩ := pass
    have sizes := Nat.max_le.mp scope
    have fn := (ihf pf sizes.1 kg localTypes).2 allow
    obtain ⟨a,ha⟩ := (ihu pu sizes.2 kg localTypes).1
    have build (b : Ty) (hb : F1.HasKind d b .star) : F1.HasType d g (.app f u) b :=
      .app (fn (.arr a b) (.arr (F1.Boundary.typing_is_proper ha) hb)) ha
    exact ⟨⟨_,build bot (bot_kind _)⟩, fun _ => build⟩

/-- With well-kinded declarations, the structural test constructs an F₁
derivation under the same assumptions. It can choose a new result type. -/
theorem first_of_check (pass : check 0 m = true) (scope : freeWidth m ≤ g.length)
    (kg : ∀ v ∈ g, F1.HasKind d v .star) : ∃ a, F1.HasType d g m a :=
  (synth m pass scope kg (by intro i hi; omega)).1

/-- In a fixed atomic context the two calculi type precisely the same
normal subjects. The result types are existential on both sides. -/
theorem lower (h : HasType d g m a) (norm : redexes m = 0) (atoms : AtomicTail 0 g)
    (kg : ∀ v ∈ g, F1.HasKind d v .star) : ∃ b, F1.HasType d g m b :=
  first_of_check (source_check h norm atoms) (source_scope h) kg

theorem fixed_iff (norm : redexes m = 0) (atoms : AtomicTail 0 g)
    (kg : ∀ v ∈ g, F1.HasKind d v .star) :
    (∃ a, HasType d g m a) ↔ ∃ b, F1.HasType d g m b :=
  ⟨fun ⟨_,h⟩ => lower h norm atoms kg, fun ⟨a,h⟩ => ⟨a,F1.Embedding.hasType_embed h⟩⟩

/-- In a first-order ambient kind context, this is a witness for the
project's full existential definition of F₁ typability. -/
theorem typable_in_context (h : HasType d g m a) (norm : redexes m = 0)
    (hd : F1.FirstContext d) (atoms : AtomicTail 0 g)
    (kg : ∀ v ∈ g, F1.HasKind d v .star) : F1.Typable m := by
  obtain ⟨b,typed⟩ := lower h norm atoms kg
  exact ⟨d,g,b,hd,kg,typed⟩

/-- The necessary and sufficient condition is executable on the raw subject. -/
theorem check_iff (norm : redexes m = 0) (atoms : AtomicTail 0 g)
    (kg : ∀ v ∈ g, F1.HasKind d v .star) :
    (∃ a, HasType d g m a) ↔ freeWidth m ≤ g.length ∧ check 0 m = true := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨source_scope h, source_check h norm atoms⟩
  · rintro ⟨scope,pass⟩
    obtain ⟨a,h⟩ := first_of_check pass scope kg
    exact ⟨a, F1.Embedding.hasType_embed h⟩


/-- In the two-atom context of the projection, the discarded argument
automatically has an F₁ type whenever it is normal and has an Fω type. -/
theorem discarded (h : HasType Splice.D Splice.G t a) (norm : redexes t = 0) :
    ∃ b, F1.HasType Splice.D Splice.G t b := by
  apply lower h norm
  · intro i a _ look
    have mem := List.mem_of_getElem? look
    simp only [Splice.G, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ⟨_,.refl⟩
  · intro a mem
    simp only [Splice.G, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact .var rfl

/-- The local binder can be applied to itself and then to y. The
external x cannot be applied to y under the fixed atomic declarations. -/
theorem controls :
    (∃ a, F1.HasType Splice.D Splice.G (.lam (.app (.app (.var 0) (.var 0)) (.var 1))) a) ∧
    ¬ ∃ a, HasType Splice.D Splice.G (.app (.var 1) (.var 0)) a := by
  constructor
  · apply first_of_check (by decide) (by decide)
    intro a mem
    simp only [Splice.G, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact .var rfl
  · rintro ⟨_,h⟩
    obtain ⟨bad,_⟩ := atomic_head h (i := 1) (.app .var) rfl (Conv.refl (a := Splice.X))
    cases bad

end FrontierResearch.Lowering.AtomicNormal
