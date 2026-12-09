import FrontierResearch.Lowering.ClosedObservationDecoder
import FrontierResearch.Lowering.GenericInterfaceSelectors

/-! Which additional application of G can a closed type function compute from
a fixed finite tuple of proper observations of G? -/
namespace FrontierResearch.Lowering.FiniteObservationDecoder

open Problem5 Problem5.Omega ConversionNormal ConversionKeys LocalKinding
open UnaryProbe GenericInterfaceSelectors LocalColumns

private theorem proper_context (n : Nat) : ProperOnly (List.replicate n .star) := by
  intro i k h
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  simpa using eq.symm

/-- Read the final body of a beta-normal closed n-argument type function. -/
private theorem normal_body (n : Nat) (hk : HasKind [] t (arrows n k)) (hn : BetaNormal t) :
    ∃ b, t = abstractArgs n b ∧ HasKind (List.replicate n .star) b k ∧ BetaNormal b := by
  induction n generalizing k with
  | zero => exact ⟨t,rfl,hk,hn⟩
  | succ n ih =>
    obtain ⟨f,eq,kf,nf⟩ := ih hk
    obtain ⟨b,rfl⟩ := function_head (proper_context n) kf nf
    cases kf with
    | abs kb =>
      cases nf with
      | abs nb => exact ⟨b, eq, by simpa [List.replicate_succ] using kb, nb⟩

private theorem apply_congr (c : Conv t u) (args : List Ty) :
    Conv (applyArgs t args) (applyArgs u args) := by
  induction args with
  | nil => exact c
  | cons a more ih => exact .app ih .refl

/-- A closed type constructor that produces a universal and an arrow at two
tuples must always return one fixed coordinate of its input. This also
excludes the zero-coordinate case. -/
theorem mixed_outputs_projection (hd : HasKind [] D (arrows n .star))
    (xs ys : Fin n → Ty) (first : Conv (applyVector D xs) (.all k b))
    (second : Conv (applyVector D ys) (.arr t u)) :
    ∃ i : Fin n, ∀ v : Fin n → Ty, Conv (applyVector D v) (v i) := by
  obtain ⟨body,eq,kb,nb⟩ := normal_body n (key_kind hd) (key hd).property.1
  have full : Conv D (abstractArgs n body) := eq ▸ (key hd).property.2
  have run (v : Fin n → Ty) : Conv (applyVector D v) (body.subst (atIndex v)) := by
    have beta := apply_abstract (List.ofFn v) body
    rw [List.length_ofFn] at beta
    exact (apply_congr full (List.ofFn v)).trans beta
  rcases proper_head (proper_context n) kb nb with ⟨i,look,rfl⟩ | ⟨a,b,rfl⟩ | ⟨k,b,rfl⟩
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp look
    let j : Fin n := ⟨i, by simpa using lt⟩
    refine ⟨j, fun v => ?_⟩
    have result := run v
    change Conv (applyVector D v) (atIndex v j.val) at result
    rwa [atIndex_eq] at result
  · exact False.elim (arrow_ne_all ((run xs).sym.trans first))
  · exact False.elim (arrow_ne_all (second.sym.trans (run ys)))

def observes (D : Ty) (points : Fin n → Ty) (B G : Ty) : Prop :=
  Conv (applyVector D (fun i => .app G (points i))) (.app G B)

private theorem available (i : Fin n) (eq : Conv (points i) B) (G : Ty) :
    observes (projection i) points B G := (selects_raw i _).trans (.app .refl eq)

/-- For a universal target point, the identity and diagonal arrow inputs of
issue 4 suffice. A decoder exists iff the tuple already contains the target,
up to conversion. No restriction on the tuple length or repeated points. -/
theorem two_tests_iff (points : Fin n → Ty) :
    (∃ D, HasKind [] D (arrows n .star) ∧
      observes D points (.all k b) idInput ∧ observes D points (.all k b) arrowInput) ↔
    ∃ i, Conv (points i) (.all k b) := by
  constructor
  · rintro ⟨D,hd,first,second⟩
    have h₀ := first.trans (show Conv (.app idInput (.all k b)) (.all k b) from .beta)
    have h₁ := second.trans
      (show Conv (.app arrowInput (.all k b)) (.arr (.all k b) (.all k b)) from .beta)
    obtain ⟨i,read⟩ := mixed_outputs_projection hd _ _ h₀ h₁
    have back : Conv (applyVector D (fun j => .app idInput (points j))) (points i) :=
      (read _).trans (show Conv (.app idInput (points i)) (points i) from .beta)
    exact ⟨i,back.sym.trans h₀⟩
  · rintro ⟨i,eq⟩
    exact ⟨projection i, F1.Embedding.hasKind_embed (projection_kind i), available i eq _, available i eq _⟩

/-- For every closed unary G, the target point B can have any shape. Two
constant G give the different outer shapes, and the identity recovers B. -/
theorem all_closed_iff (points : Fin n → Ty) :
    (∃ D, HasKind [] D (arrows n .star) ∧ ∀ G, HasKind [] G Finite.unaryKind → observes D points B G) ↔
    ∃ i, Conv (points i) B := by
  constructor
  · rintro ⟨D,hd,law⟩
    let U := Rigid.unitTy
    let W := Ty.arr U U
    let cU := Ty.abs .star U
    let cW := Ty.abs .star W
    have ku : HasKind [.star] U .star := .all (.arr (.var rfl) (.var rfl))
    have h₀ := (law cU (.abs ku)).trans (show Conv (.app cU B) U from .beta)
    have h₁ := (law cW (.abs (.arr ku ku))).trans (show Conv (.app cW B) W from .beta)
    obtain ⟨i,read⟩ := mixed_outputs_projection hd _ _ h₀ h₁
    have ident := law idInput (.abs (.var rfl))
    have back : Conv (applyVector D (fun j => .app idInput (points j))) (points i) :=
      (read _).trans (show Conv (.app idInput (points i)) (points i) from .beta)
    exact ⟨i,back.sym.trans (ident.trans (show Conv (.app idInput B) B from .beta))⟩
  · rintro ⟨i,eq⟩
    exact ⟨projection i, F1.Embedding.hasKind_embed (projection_kind i), fun G _ => available i eq G⟩

private def universals : Ty → Nat
  | .all _ b => universals b + 1
  | _ => 0

private def tower : Nat → Ty
  | 0 => Rigid.unitTy
  | k+1 => .all .star (tower k)

private theorem tower_depth (k : Nat) : universals (tower k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem tower_normal (k : Nat) : BetaNormal (tower k) := by
  induction k with
  | zero => exact .all (.arr .var .var)
  | succ k ih => exact .all ih

private theorem tower_identity (k : Nat) : F1.HasType d [] Term.identity (tower k) := by
  induction k generalizing d with
  | zero => exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  | succ k ih => exact .gen (ih (d := .star :: d))

/-- Every preselected finite list misses an inhabited closed test point,
even when the evaluator may be chosen after seeing that new point.
Only the identity and diagonal-arrow unary constructors are used. -/
theorem fresh_inhabited_test (points : Fin n → Ty) (hk : ∀ i, HasKind [] (points i) .star) :
    ∃ b, F1.HasType [] [] Term.identity (.all .star b) ∧
      ¬ ∃ D, HasKind [] D (arrows n .star) ∧
        observes D points (.all .star b) idInput ∧ observes D points (.all .star b) arrowInput := by
  let depths := List.ofFn (fun i => universals (key (hk i)).val)
  let bound := depths.max?.getD 0
  refine ⟨tower bound,tower_identity (bound+1),?_⟩
  intro decoder
  obtain ⟨i,eq⟩ := (two_tests_iff points).mp decoder
  have same := (key (hk i)).property.2.sym.trans eq
  obtain ⟨z,l,r⟩ := ConversionCore.convJoin same
  have left := normalStarEq (key (hk i)).property.1 l
  have right := normalStarEq (tower_normal (bound+1)) r
  have deep := congrArg universals (left.symm.trans right)
  change universals (key (hk i)).val = universals (tower (bound+1)) at deep
  rw [tower_depth] at deep
  have mem : universals (key (hk i)).val ∈ depths := List.mem_ofFn.mpr ⟨i,rfl⟩
  have small : universals (key (hk i)).val ≤ bound := List.le_max?_getD_of_mem mem
  omega

end FrontierResearch.Lowering.FiniteObservationDecoder
