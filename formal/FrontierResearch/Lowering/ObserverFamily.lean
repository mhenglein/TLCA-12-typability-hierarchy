import FrontierResearch.Lowering.ObserverPairs

/-! Exactly which ordinary arrow outputs one observer can realize at a finite
family of closed monomorphic unary constructors. -/
namespace FrontierResearch.Lowering.ObserverFamily

open Problem5 Problem5.Omega ConversionCore ConversionNormal MonomorphicObservation
open ObserverPairs (Ordinary)

abbrev Row (n : Nat) := Fin (n + 1) → Ty

/-- The same expression must construct the whole row. The third rule applies
each coordinate's unary tree to its own current value. -/
inductive Generated (d : List Kind) (trees : Row n) : Row n → Prop where
  | var (look : d[i]? = some Kind.star) : Generated d trees (fun _ => .var i)
  | arr : Generated d trees a → Generated d trees b → Generated d trees (fun i => .arr (a i) (b i))
  | step : Generated d trees a → Generated d trees (fun i => instantiate (trees i) (a i))

private def leftSeed : Ty → Ty → Ty
  | .arr l _, .arr a _ => leftSeed l a
  | _, y => y

/-- Every unary monomorphic tree has a leaf. When its instantiated output
is ordinary, following that leaf recovers the unique normal argument. -/
private theorem peel (tree : ArrowTree t) (out : Ordinary y) (hit : Conv (instantiate t a) y) :
    Ordinary (leftSeed t y) ∧ Conv a (leftSeed t y) ∧ instantiate t (leftSeed t y) = y := by
  induction tree generalizing y with
  | var => exact ⟨out, hit, rfl⟩
  | @arr l r _ _ il ir =>
    obtain ⟨x, z, rfl, ox, oz, cx, cz⟩ := ObserverPairs.arrow_parts out hit
    obtain ⟨os, cs, left⟩ := il ox cx
    obtain ⟨ot, ct, right⟩ := ir oz cz
    have eq := ObserverPairs.same_normal (ObserverPairs.normal os) (ObserverPairs.normal ot) (cs.sym.trans ct)
    refine ⟨os, cs, ?_⟩
    change Ty.arr (instantiate l (leftSeed l x)) (instantiate r (leftSeed l x)) = _
    rw [left, eq, right]

private def dom : Ty → Ty
  | .arr a _ => a
  | _ => .var 0

private def cod : Ty → Ty
  | .arr _ b => b
  | _ => .var 0

private theorem project (oy : Ordinary y) (h : Conv (.arr a b) y) :
    y = .arr (dom y) (cod y) ∧ Ordinary (dom y) ∧ Ordinary (cod y) ∧ Conv a (dom y) ∧ Conv b (cod y) := by
  obtain ⟨_, _, rfl, x, z, l, r⟩ := ObserverPairs.arrow_parts oy h
  exact ⟨rfl, x, z, l, r⟩

private def Rel (base : List Kind) (trees : Row n) : Kind → Row n → Prop
  | .star, a => ∀ (y : Row n), (∀ i, Ordinary (y i)) → (∀ i, Conv (a i) (y i)) → Generated base trees y
  | .arr k l, f => ∀ (a : Row n), Rel base trees k a → Rel base trees l (fun i => .app (f i) (a i))

private theorem rel_conv (k : Kind) (h : Rel base trees k a) (cv : ∀ i, Conv (b i) (a i)) :
    Rel base trees k b := by
  induction k generalizing a b with
  | star => exact fun y oy c => h y oy (fun i => (cv i).sym.trans (c i))
  | arr k l _ ih => exact fun v hv => ih (h v hv) (fun i => .app (cv i) .refl)

private theorem rel_var {trees : Row n} (look : d[i]? = some Kind.star) :
    Rel d trees .star (fun _ => .var i) := by
  intro y oy cv
  have eq : (fun _ => Ty.var i) = y := funext fun j =>
    ObserverPairs.same_normal .var (ObserverPairs.normal (oy j)) (cv j)
  exact eq ▸ Generated.var look

private theorem rel_arrow (a : Rel d trees .star x) (b : Rel d trees .star z) :
    Rel d trees .star (fun i => .arr (x i) (z i)) := by
  intro y oy cv
  have proj i := project (oy i) (cv i)
  have l := a (fun i => dom (y i)) (fun i => (proj i).2.1) (fun i => (proj i).2.2.2.1)
  have r := b (fun i => cod (y i)) (fun i => (proj i).2.2.1) (fun i => (proj i).2.2.2.2)
  have eq := funext fun i => (proj i).1
  exact eq.symm ▸ Generated.arr l r

private theorem rel_inputs {trees : Row n} (ht : ∀ i, ArrowTree (trees i)) :
    Rel d trees Finite.unaryKind (fun i => .abs .star (trees i)) := by
  intro a ha y oy cv
  have split i := peel (ht i) (oy i) (Conv.beta.sym.trans (cv i))
  have pre := ha (fun i => leftSeed (trees i) (y i)) (fun i => (split i).1) (fun i => (split i).2.1)
  have eq := funext fun i => (split i).2.2
  exact eq ▸ Generated.step pre

private abbrev Env (base : List Kind) (trees : Row n) (d : List Kind) (s : Fin (n+1) → Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → Rel base trees k (fun j => s j i)

private theorem beta_sub (b : Ty) (s : Nat → Ty) (x : Ty) :
    Conv (.app (.abs k (b.subst (liftSub s))) x) (b.subst (pushSub s id x)) := by
  rw [← instantiateAbsSub]
  have h : upRen id = id := by funext i; cases i <;> rfl
  rw [h, renameId]
  exact .beta

private theorem fundamental {trees : Row n} (hk : HasKind d m k) (env : Env base trees d s) :
    Rel base trees k (fun j => m.subst (s j)) := by
  induction hk generalizing s with
  | var look => exact env look
  | arr _ _ l r => exact rel_arrow (l env) (r env)
  | all => exact fun y oy cv => False.elim (ObserverPairs.all_disjoint (oy 0) (cv 0))
  | @abs q d b k _ ih =>
    intro a ha
    have ext : Env base trees (q :: d) (fun j => pushSub (s j) id (a j)) := by
      intro i k entry
      cases i with
      | zero => cases Option.some.inj entry; exact ha
      | succ i => simpa [pushSub, renameId] using env (i := i) entry
    exact rel_conv k (ih ext) (fun j => beta_sub b (s j) (a j))
  | app _ _ f u => exact f env _ (u env)

private theorem realize_body {trees : Row n} (p : Generated d trees y) :
    ∃ b, HasKind (Finite.unaryKind :: d) b .star ∧
      ∀ i, Conv (instantiate b (.abs .star (trees i))) (y i) := by
  induction p with
  | @var j hj => exact ⟨.var (j+1), .var (i := j+1) hj, fun _ => .refl⟩
  | arr _ _ il ir =>
    obtain ⟨l, hk, l⟩ := il
    obtain ⟨r, hj, r⟩ := ir
    exact ⟨.arr _ _, .arr hk hj, fun i => .arr (l i) (r i)⟩
  | step _ ih =>
    obtain ⟨b, hk, h⟩ := ih
    exact ⟨.app (.var 0) b, .app (.var rfl) hk, fun i => Conv.beta.trans (LocalKinding.inst_congr .refl (h i))⟩

theorem normal_family_iff {trees y : Row n} (hd : UnaryProbe.ProperOnly d)
    (ht : ∀ i, ArrowTree (trees i)) (oy : ∀ i, Ordinary (y i)) :
    (∃ h, HasKind d h Finite.highKind ∧ ∀ i, Conv (.app h (.abs .star (trees i))) (y i)) ↔
    Generated d trees y := by
  constructor
  · rintro ⟨h, hk, cv⟩
    have env : Env d trees d (fun _ => Ty.var) := by
      intro i k look
      cases hd look
      exact rel_var look
    have obs := fundamental hk env (fun i => Ty.abs .star (trees i)) (rel_inputs ht) y oy
    apply obs
    simpa only [tyIdentity] using cv
  · intro pair
    obtain ⟨b, hk, h⟩ := realize_body pair
    exact ⟨.abs Finite.unaryKind b, .abs hk, fun i => Conv.beta.trans (h i)⟩

/-- The canonical tree of a raw well-kinded closed monomorphic unary input.
The fallback is unreachable under the hypotheses of `input_spec`. -/
def inputTree (hk : HasKind [] g Finite.unaryKind) : Ty :=
  match (ConversionKeys.key hk).val with
  | .abs .star b => b
  | _ => .var 0

private theorem mono_normal (h : ArrowTree t) : BetaNormal t := by
  induction h with
  | var => exact .var
  | arr _ _ l r => exact .arr l r

theorem input_spec (hk : HasKind [] g Finite.unaryKind) (fg : ForallFree g) :
    ArrowTree (inputTree hk) ∧ Conv g (.abs .star (inputTree hk)) := by
  obtain ⟨t, ht, _, h⟩ := forallFree_closed_arrow hk fg
  have hit := LocalKinding.key_of_normal hk (BetaNormal.abs (mono_normal ht)) h
  unfold inputTree
  rw [hit]
  exact ⟨ht, h⟩

/-- Exact for any nonempty finite family. The source inputs may contain
redexes and independent indices may denote convertible constructors. -/
theorem realizable_iff {g y : Row n} (hd : UnaryProbe.ProperOnly d)
    (hk : ∀ i, HasKind [] (g i) Finite.unaryKind) (fg : ∀ i, ForallFree (g i))
    (oy : ∀ i, Ordinary (y i)) :
    (∃ h, HasKind d h Finite.highKind ∧ ∀ i, Conv (.app h (g i)) (y i)) ↔
      Generated d (fun i => inputTree (hk i)) y := by
  have ht i := input_spec (hk i) (fg i)
  rw [← normal_family_iff hd (fun i => (ht i).1) oy]
  constructor
  · rintro ⟨h, k, cv⟩
    exact ⟨h, k, fun i => (Conv.app .refl (ht i).2.sym).trans (cv i)⟩
  · rintro ⟨h, k, cv⟩
    exact ⟨h, k, fun i => (Conv.app .refl (ht i).2).trans (cv i)⟩

/-- An empty family imposes no demand in any ambient kind context. -/
theorem empty_family (d : List Kind) (g y : Fin 0 → Ty) :
    ∃ h, HasKind d h Finite.highKind ∧ ∀ i, Conv (.app h (g i)) (y i) :=
  ⟨.abs Finite.unaryKind Rigid.unitTy, .abs (.all (.arr (.var rfl) (.var rfl))), fun i => i.elim0⟩

private def weight : Ty → Nat
  | .arr a b => weight a + weight b + 1
  | _ => 1

private def isArrow : Ty → Bool
  | .arr _ _ => true
  | _ => false

private theorem weight_le (t : ArrowTree k) (a : Ty) : weight a ≤ weight (instantiate k a) := by
  induction t with
  | var => exact Nat.le_refl _
  | @arr l r _ _ il ir =>
    change _ ≤ weight (instantiate l a) + weight (instantiate r a) + 1
    omega

private theorem weight_lt (t : ArrowTree k) (s : isArrow k = true) (a : Ty) :
    weight a < weight (instantiate k a) := by
  cases t with
  | var => contradiction
  | @arr l r hl _ =>
    change _ < weight (instantiate l a) + weight (instantiate r a) + 1
    have := weight_le hl a
    omega

private theorem seed_filled (t : ArrowTree k) (a : Ty) : leftSeed k (instantiate k a) = a := by
  induction t with
  | var => rfl
  | arr _ _ il _ => exact il

private def variableRow (d : List Kind) (y : Row n) : Bool :=
  match y 0 with
  | .var j => decide (d[j]? = some .star ∧ ∀ i, y i = .var j)
  | _ => false

private theorem variable_sound (h : variableRow d y = true) : Generated d trees y := by
  unfold variableRow at h
  split at h
  next j _ =>
    obtain ⟨look, eq⟩ := of_decide_eq_true h
    rw [funext eq]
    exact .var look
  all_goals contradiction

private def predecessor (trees y : Row n) : Row n := fun i => leftSeed (trees i) (y i)

private def search (d : List Kind) (trees : Row n) (useStep : Bool) : Nat → Row n → Bool
  | 0, _ => false
  | k+1, y =>
    variableRow d y ||
      (decide (∀ i, Ty.arr (dom (y i)) (cod (y i)) = y i) &&
       search d trees useStep k (fun i => dom (y i)) &&
       search d trees useStep k (fun i => cod (y i))) ||
      (useStep && decide (∀ i, instantiate (trees i) (predecessor trees y i) = y i) &&
       search d trees useStep k (predecessor trees y))

private theorem search_sound (k : Nat) (h : search d trees flag k y = true) : Generated d trees y := by
  induction k generalizing y with
  | zero => contradiction
  | succ k ih =>
    simp only [search, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (hv | ⟨⟨eq, l⟩, r⟩) | ⟨⟨_, eq⟩, middle⟩
    · exact variable_sound hv
    · exact (funext eq) ▸ Generated.arr (ih l) (ih r)
    · exact (funext eq) ▸ Generated.step (ih middle)

private theorem search_complete {trees y : Row n} (ht : ∀ i, ArrowTree (trees i))
    (p : Generated d trees y) (j : Fin (n+1)) (flag : Bool)
    (off : flag = false → ∀ i, trees i = .var 0) (on : flag = true → isArrow (trees j) = true)
    (k : Nat) (enough : weight (y j) < k) : search d trees flag k y = true := by
  induction p generalizing k with
  | var look =>
    cases k with
    | zero => omega
    | succ k => simp [search, variableRow, look]
  | @arr x y _ _ il ir =>
    cases k with
    | zero => omega
    | succ k =>
      change weight (x j) + weight (y j) + 1 < k+1 at enough
      have l := il k (by omega)
      have r := ir k (by omega)
      simp [search, dom, cod, l, r]
  | @step x _ ih =>
    cases flag with
    | false =>
      have eq : (fun i => instantiate (trees i) (x i)) = x := by
        funext i
        rw [off rfl i]
        rfl
      rw [eq] at enough ⊢
      exact ih k enough
    | true =>
      cases k with
      | zero => omega
      | succ k =>
        change weight (instantiate (trees j) (x j)) < k+1 at enough
        have growth := weight_lt (ht j) (on rfl) (x j)
        have smaller := ih k (by omega)
        have pre : predecessor trees (fun i => instantiate (trees i) (x i)) = x :=
          funext fun i => seed_filled (ht i) (x i)
        simp [search, pre, smaller]

/-- Decide membership in the finite-tuple grammar. If all inputs are the
identity there is no application step to try. Otherwise fix one coordinate
whose input has an arrow. Every recursive step shrinks its output tree. -/
def accepts (d : List Kind) (trees y : Row n) : Bool :=
  match (List.finRange (n+1)).find? (fun i => isArrow (trees i)) with
  | some j => search d trees true (weight (y j) + 1) y
  | none => search d trees false (weight (y 0) + 1) y

theorem accepts_iff {trees y : Row n} (ht : ∀ i, ArrowTree (trees i)) :
    accepts d trees y = true ↔ Generated d trees y := by
  unfold accepts
  split
  next j found =>
    exact ⟨search_sound _, fun p => search_complete ht p j true (by simp)
      (fun _ => List.find?_some (p := fun i => isArrow (trees i)) found) _ (Nat.lt_succ_self _)⟩
  next missing =>
    have same (i : Fin (n+1)) : trees i = .var 0 := by
      have no := List.find?_eq_none.mp missing i (List.mem_finRange i)
      have nonArrow {t : Ty} (tree : ArrowTree t) (h : ¬ isArrow t = true) : t = .var 0 := by
        cases tree with
        | var => rfl
        | arr => exact False.elim (h rfl)
      exact nonArrow (ht i) no
    exact ⟨search_sound _, fun p => search_complete ht p 0 false (fun _ => same)
      (by simp) _ (Nat.lt_succ_self _)⟩

/-- A decision on the normalized raw inputs and requested ordinary outputs
is equivalent to existence of an unrestricted Fω observer. -/
theorem accepts_iff_observer {g y : Row n} (hd : UnaryProbe.ProperOnly d)
    (hk : ∀ i, HasKind [] (g i) Finite.unaryKind) (fg : ∀ i, ForallFree (g i))
    (oy : ∀ i, Ordinary (y i)) :
    accepts d (fun i => inputTree (hk i)) y = true ↔
      ∃ h, HasKind d h Finite.highKind ∧ ∀ i, Conv (.app h (g i)) (y i) :=
  (accepts_iff (fun i => (input_spec (hk i) (fg i)).1)).trans (realizable_iff hd hk fg oy).symm

/-- Convertible input coordinates give literally equal ordinary outputs. -/
theorem equal_coordinates {g y : Row n} (oy : ∀ i, Ordinary (y i))
    (realized : ∃ h, HasKind d h Finite.highKind ∧ ∀ i, Conv (.app h (g i)) (y i))
    (eq : Conv (g i) (g j)) : y i = y j := by
  obtain ⟨h, _, out⟩ := realized
  exact ObserverPairs.same_normal (ObserverPairs.normal (oy i)) (ObserverPairs.normal (oy j))
    ((out i).sym.trans ((Conv.app .refl eq).trans (out j)))

private def three (a b c : Ty) : Row 2 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

/-- The first three tests use distinct inputs I, D and λX.X→(X→X).
One and two simultaneous applications succeed. A mismatched third output,
unequal demands at repeated inputs, and unequal demands on an all-identity
family all fail. Equal all-identity demands still succeed. -/
theorem controls :
    let x := Ty.var 0
    let xx := Ty.arr x x
    let tri := three x xx (.arr x xx)
    accepts [.star] tri tri = true ∧
    accepts [.star] tri (fun i => instantiate (tri i) (tri i)) = true ∧
    accepts [.star] tri (three x xx x) = false ∧
    accepts [.star] (three x xx xx) (three x xx x) = false ∧
    accepts [.star] (fun _ => x) (three x x xx) = false ∧
    accepts [.star] (fun _ => x) (three xx xx xx) = true := by
  decide

end FrontierResearch.Lowering.ObserverFamily
