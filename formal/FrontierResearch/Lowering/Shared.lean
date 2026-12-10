import FrontierResearch.Lowering.Rigid

/-! A high universal in a shared term-variable declaration. Each occurrence may
choose its own order-two function. Only a single observed unary input is fixed. -/
namespace FrontierResearch.Lowering.Shared

open Problem5 Problem5.Omega ConversionCore

inductive Pattern where
  | hole
  | arr (a b : Pattern)

def Pattern.fill : Pattern → Ty → Ty
  | .hole, t => t
  | .arr a b, t => .arr (a.fill t) (b.fill t)

theorem Pattern.kind (p : Pattern) (h : F1.HasKind d t .star) :
    F1.HasKind d (p.fill t) .star := by
  induction p with
  | hole => exact h
  | arr _ _ ia ib => exact .arr ia ib

theorem Pattern.omegaKind (p : Pattern) (h : HasKind d t .star) :
    HasKind d (p.fill t) .star := by
  induction p with
  | hole => exact h
  | arr _ _ ia ib => exact .arr ia ib

theorem Pattern.congr (p : Pattern) (h : Conv s t) :
    Conv (p.fill s) (p.fill t) := by
  induction p with
  | hole => exact h
  | arr _ _ ia ib => exact .arr ia ib

theorem Pattern.sub (p : Pattern) (a : Ty) (s : Nat → Ty) :
    (p.fill a).subst s = p.fill (a.subst s) := by
  induction p with
  | hole => rfl
  | arr _ _ ia ib => simp only [Pattern.fill, Ty.subst, ia, ib]

/-- Substitutions that agree on the kind context agree throughout a well-kinded type. -/
theorem scoped_sub (h : HasKind d t k) {r s : Nat → Ty}
    (agree : ∀ i q, d[i]? = some q → r i = s i) : t.subst r = t.subst s := by
  have lift {d : List Kind} {q : Kind} {r s : Nat → Ty} (h : ∀ i k, d[i]? = some k → r i = s i) :
      ∀ i k, (q :: d)[i]? = some k → liftSub r i = liftSub s i := by
    intro i k hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (Ty.rename Nat.succ) (h i k hi)
  induction h generalizing r s with
  | var hv => exact agree _ _ hv
  | arr _ _ ia ib => simp only [Ty.subst, ia agree, ib agree]
  | all _ ib => simp only [Ty.subst, ib (lift agree)]
  | abs _ ib => simp only [Ty.subst, ib (lift agree)]
  | app _ _ iF ia => simp only [Ty.subst, iF agree, ia agree]

/-- A constructor kinded in the empty source context is fixed by any substitution. -/
theorem closed_omega_sub (h : HasKind [] t k) (s : Nat → Ty) : t.subst s = t :=
  (scoped_sub h (r := s) (s := Ty.var) (by simp)).trans (tyIdentity t)

theorem closed_sub (h : F1.HasKind [] t k) (s : Nat → Ty) : t.subst s = t :=
  closed_omega_sub (F1.Embedding.hasKind_embed h) s

/-- A closed first-order constructor has the same kind in any kind context. -/
theorem closed_kind (h : F1.HasKind [] t k) : F1.HasKind d t k := by
  simpa only [tyIdentity] using F1.Boundary.kind_subst (e := d) (s := Ty.var) h (by simp)

def highScheme (g : Ty) (p : Pattern) : Ty :=
  .all Rigid.high (p.fill (.app (.var 0) g))

def lowScheme (p : Pattern) : Ty := .all .star (p.fill (.var 0))

/-- The observation is written in the surrounding context. Shift it under H
so that subsequent instantiation removes only H and keeps its free variables. -/
def highAt (g : Ty) (p : Pattern) : Ty := highScheme (g.rename Nat.succ) p

theorem highAt_kind (hg : F1.HasKind d g Rigid.unary) (p : Pattern) :
    HasKind d (highAt g p) .star := by
  have shifted : F1.HasKind (Rigid.high :: d) (g.rename Nat.succ) Rigid.unary := by
    rw [← ConversionNormal.substVarRename]
    exact F1.Boundary.kind_subst hg (fun {_ _} hi _ => .var hi)
  exact .all (p.omegaKind (.app (.var rfl) (F1.Embedding.hasKind_embed shifted)))

theorem low_kind (p : Pattern) : F1.HasKind d (lowScheme p) .star :=
  .all (p.kind (.var rfl))

theorem highAt_use (hg : F1.HasKind d g Rigid.unary)
    (hb : F1.HasKind (Rigid.unary :: d) b .star) (h : HasType d ctx m (highAt g p)) :
    HasType d ctx m (p.fill (instantiate b g)) := by
  have applied := HasType.inst h (HasKind.abs (F1.Embedding.hasKind_embed hb))
  simp only [instantiate, Pattern.sub, Ty.subst, tySR, tyIdentity] at applied
  exact .conv applied (p.congr .beta)
    (F1.Embedding.hasKind_embed (p.kind (F1.Boundary.kind_instantiate hb hg)))

theorem low_use (p : Pattern) (hg : F1.HasKind d g Rigid.unary)
    (hb : F1.HasKind (Rigid.unary :: d) b .star) (h : F1.HasType d ctx m (lowScheme p)) :
    F1.HasType d ctx m (p.fill (instantiate b g)) := by
  simpa only [lowScheme, instantiate, Pattern.sub, Ty.subst] using
    F1.HasType.inst h (F1.Boundary.kind_instantiate hb hg)

private theorem highAt_closed (hg : F1.HasKind [] g Rigid.unary) :
    highAt g p = highScheme g p := by
  unfold highAt
  rw [← ConversionNormal.substVarRename, closed_sub hg]

private theorem high_kind (hg : F1.HasKind [] g Rigid.unary) (p : Pattern) :
    HasKind [] (highScheme g p) .star := highAt_closed hg ▸ highAt_kind hg p

private theorem high_use (hg : F1.HasKind [] g Rigid.unary)
    (hb : F1.HasKind [Rigid.unary] b .star) (h : HasType [] ctx m (highScheme g p)) :
    HasType [] ctx m (p.fill (instantiate b g)) := highAt_use hg hb ((highAt_closed hg).symm ▸ h)

/-- A none entry is one shared scheme. At a use, the client supplies an F₁
body B under g : ★→★, which the source abstracts to the high constructor λg.B.
The client syntax has no target term-typing premise. -/
inductive Client (g : Ty) (p : Pattern) : List (Option Ty) → Term → Ty → Prop where
  | ordinary : c[i]? = some (some a) → F1.HasKind [] a .star → Client g p c (.var i) a
  | use : c[i]? = some none → F1.HasKind [Rigid.unary] b .star →
      Client g p c (.var i) (p.fill (instantiate b g))
  | lam : F1.HasKind [] a .star → Client g p (some a :: c) m b →
      Client g p c (.lam m) (.arr a b)
  | app : Client g p c f (.arr a b) → Client g p c u a → Client g p c (.app f u) b
  | conv : Client g p c m a → Conv a b → F1.HasKind [] b .star → Client g p c m b

def declarations (scheme : Ty) (c : List (Option Ty)) : List Ty :=
  c.map (fun slot => slot.getD scheme)

private theorem lookup {i : Nat} {x : Option Ty} (h : c[i]? = some x) (s : Ty) :
    (declarations s c)[i]? = some (x.getD s) := by simp [declarations, List.getElem?_map, h]

/-- The same source declaration and the same target declaration are used at
every occurrence of a given variable, for arbitrarily many different bodies. -/
theorem Client.both {g : Ty} {p : Pattern} (hg : F1.HasKind [] g Rigid.unary)
    (h : Client g p c m a) :
    HasType [] (declarations (highScheme g p) c) m a ∧
    F1.HasType [] (declarations (lowScheme p) c) m a := by
  induction h with
  | ordinary hv hk => exact ⟨.var (lookup hv _) (F1.Embedding.hasKind_embed hk), .var (lookup hv _) hk⟩
  | use hv hb => exact ⟨high_use hg hb (.var (lookup hv _) (high_kind hg p)),
      low_use p hg hb (.var (lookup hv _) (low_kind p))⟩
  | lam hk _ ih => exact ⟨.lam (F1.Embedding.hasKind_embed hk) ih.1, .lam hk ih.2⟩
  | app _ _ iF iu => exact ⟨.app iF.1 iu.1, .app iF.2 iu.2⟩
  | conv _ eq hk ih =>
    exact ⟨.conv ih.1 eq (F1.Embedding.hasKind_embed hk),
      .conv ih.2 (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper ih.2) hk eq) hk⟩

theorem close_shared (hg : F1.HasKind [] g Rigid.unary) (h : Client g p [none] m a) :
    HasType [] [] (.lam m) (.arr (highScheme g p) a) ∧
    F1.HasType [] [] (.lam m) (.arr (lowScheme p) a) := by
  obtain ⟨hs, ht⟩ := h.both hg
  exact ⟨.lam (high_kind hg p) hs, .lam (low_kind p) ht⟩

/-- λp x y k. k (p x) (p y). Both calls have the same locally bound p. -/
def twoCallsBody : Term := .lam (.lam (.lam
  (.app (.app (.var 0) (.app (.var 3) (.var 2))) (.app (.var 3) (.var 1)))))

def functionPattern : Pattern := .arr .hole .hole

/-- The first actual high constructor applies its input to U. The second uses
the same application twice, producing an arrow. -/
def readBody : Ty := .app (.var 0) Rigid.unitTy
def arrowBody : Ty := .arr readBody readBody
def firstValue : Ty := instantiate readBody Conversion.identity
def secondValue : Ty := instantiate arrowBody Conversion.identity
def consumer : Ty := .arr firstValue (.arr secondValue Rigid.unitTy)
def clientType : Ty := .arr firstValue (.arr secondValue (.arr consumer Rigid.unitTy))

private theorem u_kind : F1.HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
private theorem read_kind : F1.HasKind [Rigid.unary] readBody .star := .app (.var rfl) u_kind
private theorem arrow_kind : F1.HasKind [Rigid.unary] arrowBody .star := .arr read_kind read_kind

theorem two_calls : HasType [] [] (.lam twoCallsBody)
      (.arr (highScheme Conversion.identity functionPattern) clientType) ∧
    F1.HasType [] [] (.lam twoCallsBody) (.arr (lowScheme functionPattern) clientType) := by
  have k₁ := F1.Boundary.kind_instantiate read_kind Conversion.identity_kind
  have k₂ := F1.Boundary.kind_instantiate arrow_kind Conversion.identity_kind
  have kc : F1.HasKind [] consumer .star := .arr k₁ (.arr k₂ u_kind)
  apply close_shared Conversion.identity_kind
  apply Client.lam k₁
  apply Client.lam k₂
  apply Client.lam kc
  exact .app (.app (.ordinary rfl kc) (.app (.use rfl read_kind) (.ordinary rfl k₁)))
    (.app (.use rfl arrow_kind) (.ordinary rfl k₂))

/-- The component types used by the two calls above really cannot convert. -/
theorem two_values_distinct : ¬ Conv firstValue secondValue := by
  have c : Conv firstValue Rigid.unitTy := .beta
  have hU : ConversionNormal.BetaNormal Rigid.unitTy := .all (.arr .var .var)
  intro eq
  have h : Conv Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy) := c.sym.trans (eq.trans (.arr c c))
  obtain ⟨w, hv, hw⟩ := convJoin h
  have ha := ConversionNormal.normalStarEq hU hv
  have hb := ConversionNormal.normalStarEq (.arr hU hU) hw
  have impossible := ha.symm.trans hb
  cases impossible

end FrontierResearch.Lowering.Shared
