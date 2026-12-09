import FrontierResearch.Lowering.TraceLowering
import FrontierResearch.Lowering.LocalKinding
import FrontierResearch.Lowering.Rigid

/-! Expose a term lambda at an arrow type across arbitrary implicit
generalizations, instances and conversions of first-order constructors. -/
namespace FrontierResearch.Lowering.F1Abstraction

open Problem5 Problem5.Omega ConversionCore

private abbrev Valid (d e : List Kind) (s : Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → F1.FirstKind k → F1.HasKind e (s i) k

private theorem lift_valid (h : Valid d e s) : Valid (q :: d) (q :: e) (liftSub s) := by
  intro i k hi hk
  cases i with
  | zero => exact .var hi
  | succ i => exact F1.Boundary.kind_rename (h hi hk) (fun {_ _} look => look)

private theorem ctx_lift (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, tySR, tyRS]
  rfl

/-- Simultaneous kind-correct constructor substitution throughout an F₁ term derivation. -/
theorem type_subst (h : F1.HasType d g m a)
    (env : ∀ {i k}, d[i]? = some k → F1.FirstKind k → F1.HasKind e (s i) k) :
    F1.HasType e (g.map (Ty.subst s)) m (a.subst s) := by
  induction h generalizing e s with
  | var look hk => exact .var (Finite.map_getElem? _ look) (F1.Boundary.kind_subst hk env)
  | lam hk _ ih => exact .lam (F1.Boundary.kind_subst hk env) (ih env)
  | app _ _ ihf ihu => exact .app (ihf env) (ihu env)
  | gen hb ih =>
    apply F1.HasType.gen
    rw [← ctx_lift]
    exact ih (lift_valid env)
  | inst _ hk ih =>
    rw [instSub]
    exact .inst (ih env) (F1.Boundary.kind_subst hk env)
  | conv h cv hk ih =>
    have left := F1.Boundary.kind_subst (F1.Boundary.typing_is_proper h) env
    have right := F1.Boundary.kind_subst hk env
    exact .conv (ih env)
      (ConversionReflection.reflect_conv left right (Rigid.raw_sub (F1.Embedding.conv_embed cv) s)) right

private inductive View (body : Term) : List Kind → List Ty → Ty → Prop where
  | arrow : F1.HasKind d a .star → F1.HasType d (a :: g) body b → View body d g (.arr a b)
  | all : View body (q :: d) (g.map (Ty.rename Nat.succ)) b → View body d g (.all q b)

private theorem View.subst (v : View body d g a) (h : Valid d e s) :
    View body e (g.map (Ty.subst s)) (a.subst s) := by
  induction v generalizing e s with
  | arrow hk hb => exact .arrow (F1.Boundary.kind_subst hk h) (type_subst hb h)
  | all _ ih =>
    apply View.all
    rw [← ctx_lift]
    exact ih (lift_valid h)

private abbrev Reach d g body t := ∃ u, View body d g u ∧ Conv u t

private theorem different_roots (cv : Conv (.arr a b) (.all k c)) : False := by
  obtain ⟨_, l, r⟩ := convJoin cv
  obtain ⟨_, _, rfl, _, _⟩ := TraceLowering.star_arrow l
  obtain ⟨_, eq, _⟩ := TraceLowering.star_all r
  cases eq

private theorem all_parts (cv : Conv (.all j u) (.all k v)) : j = k ∧ Conv u v := by
  obtain ⟨_, l, r⟩ := convJoin cv
  obtain ⟨x, rfl, hx⟩ := TraceLowering.star_all l
  obtain ⟨y, eq, hy⟩ := TraceLowering.star_all r
  obtain ⟨rfl, rfl⟩ := Ty.all.inj eq
  exact ⟨rfl, (starToConv hx).trans (starToConv hy).sym⟩

private theorem inst_env (hk : F1.HasKind d a k) : Valid (k :: d) d (FiniteClients.oneSub a) := by
  intro i j look hj
  cases i with
  | zero => exact (Option.some.inj look : k = j) ▸ hk
  | succ i => exact .var look

private theorem reopen_ctx (g : List Ty) (a : Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (FiniteClients.oneSub a)) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih => simp [tySR, FiniteClients.oneSub, tyIdentity, ih]

private theorem use_quantifier (h : Reach d g body (.all k b)) (ha : F1.HasKind d arg k) :
    Reach d g body (instantiate b arg) := by
  obtain ⟨u, view, cv⟩ := h
  cases view with
  | arrow => exact False.elim (different_roots cv)
  | all inner =>
    obtain ⟨rfl, bodies⟩ := all_parts cv
    have opened := inner.subst (inst_env ha)
    rw [reopen_ctx] at opened
    exact ⟨_, opened, LocalKinding.inst_congr bodies .refl⟩

private theorem lambda_reach (h : F1.HasType d g m t) :
    ∀ body, m = .lam body → Reach d g body t := by
  induction h with
  | var => intro _ impossible; cases impossible
  | lam hk hb _ => intro _ eq; cases eq; exact ⟨_, .arrow hk hb, .refl⟩
  | app => intro _ impossible; cases impossible
  | gen _ ih =>
    intro body eq
    obtain ⟨u, v, cv⟩ := ih body eq
    exact ⟨_, .all v, .all cv⟩
  | inst _ hk ih => intro body eq; exact use_quantifier (ih body eq) hk
  | conv _ cv _ ih =>
    intro body eq
    obtain ⟨u, v, prev⟩ := ih body eq
    exact ⟨_, v, prev.trans (F1.Embedding.conv_embed cv)⟩

/-- A lambda used at an arrow comes from a typing of its actual body.
The chosen domain and codomain may each differ by an F₁ conversion. -/
theorem arrow_view (hf : F1.HasType d g (.lam body) (.arr a b)) :
    ∃ a' b', F1.HasType d (a' :: g) body b' ∧ F1.Conv d .star a a' ∧ F1.Conv d .star b' b := by
  obtain ⟨u, shape, cv⟩ := lambda_reach hf body rfl
  cases shape with
  | all => exact False.elim (different_roots cv.sym)
  | arrow hk hb =>
    obtain ⟨_, l, r⟩ := convJoin cv
    obtain ⟨x, y, rfl, lx, ly⟩ := TraceLowering.star_arrow l
    obtain ⟨u, v, eq, ru, rv⟩ := TraceLowering.star_arrow r
    obtain ⟨rfl, rfl⟩ := Ty.arr.inj eq
    have ends := F1.Boundary.typing_is_proper hf
    cases ends with
    | arr ka kb =>
      exact ⟨_, _, hb,
        ConversionReflection.reflect_conv ka hk ((starToConv ru).trans (starToConv lx).sym),
        ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper hb) kb
          ((starToConv ly).trans (starToConv rv).sym)⟩

end FrontierResearch.Lowering.F1Abstraction
