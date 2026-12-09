import FrontierResearch.Lowering.Conversion
import FrontierResearch.Lowering.ConversionNormal

/-! A computable key for the finite observations of a free constructor.
Iterating full parallel development reaches the unique normal form of any
well-kinded argument. Equality of keys is exactly equality of rigid uses. -/

namespace FrontierResearch.Lowering.ConversionKeys

open Problem5 Problem5.Omega ConversionCore ConversionNormal

/-- Reduce all redexes already present, including those inside the contracted
body and argument. A newly created redex may need another pass. -/
def develop : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (develop a) (develop b)
  | .all k b => .all k (develop b)
  | .abs k b => .abs k (develop b)
  | .app (.abs _ b) a => instantiate (develop b) (develop a)
  | .app f a => .app (develop f) (develop a)

private theorem triangle {t u : Ty} (step : Par t u) : Par u (develop t) := by
  induction step with
  | var => exact .var
  | arr _ _ ia ib => exact .arr ia ib
  | all _ ib => exact .all ib
  | abs _ ib => exact .abs ib
  | @app f g a b hf _ ihf iha =>
    cases f with
    | abs k body =>
      cases hf with
      | abs hb => cases ihf with | abs ih => exact .beta ih iha
    | var _ | arr _ _ | all _ _ | app _ _ => exact .app ihf iha
  | beta _ _ ihb iha => exact parInst ihb iha

private theorem developStar {t u : Ty} (steps : Star t u) :
    Star (develop t) (develop u) := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (triangle (triangle step))

def passes : Nat → Ty → Ty
  | 0, t => t
  | n+1, t => develop (passes n t)

/-- Every finite prefix of the deterministic normalization procedure preserves conversion. -/
theorem passes_conv (n : Nat) (t : Ty) : Conv t (passes n t) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.trans (parToConv (triangle (parRefl _)))

private theorem cofinal {t u : Ty} (steps : Star t u) :
    ∃ n, Star u (passes n t) := by
  induction steps with
  | refl => exact ⟨0, .refl⟩
  | tail _ step ih =>
    obtain ⟨n, later⟩ := ih
    exact ⟨n+1, starTrans (.tail .refl (triangle step)) (developStar later)⟩

/-- No externally supplied fuel bound is assumed. -/
theorem eventually_normal {t : Ty} (hk : HasKind d t k) :
    ∃ n, BetaNormal (passes n t) := by
  obtain ⟨u, hu, hconv⟩ := normalizeKind hk
  obtain ⟨w, htw, huw⟩ := convJoin hconv
  obtain rfl := normalStarEq hu huw
  obtain ⟨n, hn⟩ := cofinal htw
  exact ⟨n, (normalStarEq hu hn) ▸ hu⟩

private def isAbs : Ty → Bool
  | .abs _ _ => true
  | _ => false

def isNormal : Ty → Bool
  | .var _ => true
  | .all _ b | .abs _ b => isNormal b
  | .arr a b => isNormal a && isNormal b
  | .app f a => !isAbs f && (isNormal f && isNormal a)

private theorem nonAbs_iff (t : Ty) : (!isAbs t) = true ↔ ∀ k b, t ≠ .abs k b := by
  cases t <;> simp [isAbs]

theorem isNormal_iff (t : Ty) : isNormal t = true ↔ BetaNormal t := by
  induction t with
  | var => exact ⟨fun _ => .var, fun _ => rfl⟩
  | arr a b ia ib =>
    simp only [isNormal, Bool.and_eq_true, ia, ib]
    exact ⟨fun ⟨x, y⟩ => .arr x y, fun h => by cases h; constructor <;> assumption⟩
  | abs k b ib => exact ⟨fun h => .abs (ib.mp h), fun h => by cases h; apply ib.mpr; assumption⟩
  | all k b ib => exact ⟨fun h => .all (ib.mp h), fun h => by cases h; apply ib.mpr; assumption⟩
  | app f a ihf iha =>
    simp only [isNormal, Bool.and_eq_true, nonAbs_iff, ihf, iha]
    exact ⟨fun ⟨noAbs, hf, ha⟩ => .app hf ha noAbs, fun h => by cases h; exact ⟨‹_›, ‹_›, ‹_›⟩⟩

private def Next (u t : Ty) : Prop := isNormal t ≠ true ∧ u = develop t

private theorem passes_develop (n : Nat) (t : Ty) :
    passes n (develop t) = develop (passes n t) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg develop ih

private theorem accessible (n : Nat) (t : Ty) (hn : BetaNormal (passes n t)) :
    Acc Next t := by
  induction n generalizing t with
  | zero => exact .intro t (fun _ step => False.elim (step.1 ((isNormal_iff t).mpr hn)))
  | succ n ih =>
    refine .intro t (fun u step => ?_)
    rw [step.2]
    exact ih _ ((passes_develop n t).symm ▸ hn)

private def keyFrom (t : Ty) (acc : Acc Next t) :
    {u : Ty // BetaNormal u ∧ Conv t u} := by
  induction acc with
  | intro t _ rec =>
    by_cases h : isNormal t = true
    · exact ⟨t, (isNormal_iff t).mp h, .refl⟩
    · let r := rec (develop t) ⟨h, rfl⟩
      exact ⟨r.val, r.property.1, .trans (parToConv (triangle (parRefl t))) r.property.2⟩

/-- A total normalizer on well-kinded arguments. The proof of termination does
not select the output. Each computing step uses only the input constructor. -/
def key {t : Ty} (hk : HasKind d t k) : {u : Ty // BetaNormal u ∧ Conv t u} :=
  keyFrom t (by obtain ⟨n, hn⟩ := eventually_normal hk; exact accessible n t hn)

theorem key_eq_iff {a b : Ty} (ha : HasKind d a k) (hb : HasKind e b j) :
    (key ha).val = (key hb).val ↔ Conv a b := by
  obtain ⟨hna, hca⟩ := (key ha).property
  obtain ⟨hnb, hcb⟩ := (key hb).property
  constructor
  · intro heq
    exact .trans hca (heq ▸ hcb.sym)
  · intro h
    obtain ⟨w, haw, hbw⟩ := convJoin (hca.sym.trans (h.trans hcb))
    exact (normalStarEq hna haw).symm.trans (normalStarEq hnb hbw)

/-- The first position with a given normal form. Duplicate observations share
one slot. An empty input produces the empty slot map. -/
def firstSlot (f : Fin n → Ty) (i : Fin n) : Fin n :=
  ⟨(List.ofFn f).idxOf (f i), by
    have mem : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa using List.idxOf_lt_length_of_mem mem⟩

private theorem firstSlot_value (f : Fin n → Ty) (i : Fin n) :
    f (firstSlot f i) = f i := by
  have mem : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i, rfl⟩
  simpa only [firstSlot, List.getElem_ofFn] using List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)

private theorem firstSlot_eq_iff (f : Fin n → Ty) (i j : Fin n) :
    firstSlot f i = firstSlot f j ↔ f i = f j := by
  constructor
  · intro eq
    exact (firstSlot_value f i).symm.trans ((congrArg f eq).trans (firstSlot_value f j))
  · intro eq
    apply Fin.ext
    exact congrArg (List.ofFn f).idxOf eq

def slots {args : Fin n → Ty} (hk : ∀ i, HasKind d (args i) k) : Fin n → Fin n :=
  firstSlot (fun i => (key (hk i)).val)

/-- Ordinary variables indexed by these slots preserve and reflect exactly
the source conversions between the observations of one free H. -/
theorem slots_exact {args : Fin n → Ty} (hk : ∀ i, HasKind d (args i) k)
    (head : Nat) (i j : Fin n) :
    Conv (.app (.var head) (args i)) (.app (.var head) (args j)) ↔
      F1.Conv (List.replicate n .star) .star (.var (slots hk i).val) (.var (slots hk j).val) := by
  have eqs : slots hk i = slots hk j ↔ Conv (args i) (args j) :=
    (firstSlot_eq_iff _ i j).trans (key_eq_iff (hk i) (hk j))
  constructor
  · intro h
    rw [eqs.mpr (Conversion.rigid_iff.mp h)]
    exact .refl (.var (List.getElem?_replicate_of_lt (slots hk j).isLt))
  · intro h
    exact Conversion.rigid_iff.mpr (eqs.mp (Fin.ext (Conversion.target_var_injective h)))

private def sample : Fin 3 → Ty
  | ⟨0, _⟩ => Conversion.identity
  | ⟨1, _⟩ => Conversion.expanded
  | _ => .abs .star (.arr (.var 0) (.var 0))

private theorem sample_kind (i : Fin 3) : HasKind [] (sample i) Conversion.unary := by
  match i with
  | ⟨0, _⟩ => exact F1.Embedding.hasKind_embed Conversion.identity_kind
  | ⟨1, _⟩ => exact F1.Embedding.hasKind_embed Conversion.expanded_kind
  | ⟨_+2, _⟩ => exact .abs (.arr (.var rfl) (.var rfl))

-- Run the actual slot computation on a duplicate class and a different class.
#guard List.ofFn (fun i => (slots sample_kind i).val) == [0, 0, 2]
#guard List.ofFn (firstSlot (n := 0) (fun _ => Conversion.identity)) == []

end FrontierResearch.Lowering.ConversionKeys
