import FrontierResearch.Lowering.PointwiseSource
import FrontierResearch.Lowering.ObserverPairs

/-! Invert a lambda at an ordinary arrow type through any number of
implicit Fω generalizations, instantiations and conversions. -/
namespace FrontierResearch.Lowering.NormalInversion

open Problem5 Problem5.Omega ConversionCore LocalSubstitution FiniteClients

theorem all_parts (cv : Conv (.all j u) (.all k v)) : j = k ∧ Conv u v := by
  obtain ⟨_, l, r⟩ := convJoin cv
  obtain ⟨x, rfl, hx⟩ := TraceLowering.star_all l
  obtain ⟨y, eq, hy⟩ := TraceLowering.star_all r
  obtain ⟨rfl, rfl⟩ := Ty.all.inj eq
  exact ⟨rfl, (starToConv hx).trans (starToConv hy).sym⟩

theorem arrow_not_all (h : Conv (.arr a b) (.all k t)) : False := by
  obtain ⟨_, l, r⟩ := convJoin h
  obtain ⟨_, _, rfl, _, _⟩ := TraceLowering.star_arrow l
  obtain ⟨_, eq, _⟩ := TraceLowering.star_all r
  cases eq

private inductive View (body : Term) : List Kind → List Ty → Ty → Prop where
  | arrow : HasKind d a .star → HasType d (a :: g) body b → View body d g (.arr a b)
  | all : View body (k :: d) (g.map (Ty.rename Nat.succ)) b → View body d g (.all k b)

theorem shift_ctx (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply, tySR, tyRS]
  rfl

theorem reopen (g : List Ty) (a : Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (oneSub a)) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih => simp [tySR, oneSub, tyIdentity, ih]

private theorem View.sub (v : View body d g t) (env : Valid d e s) :
    View body e (g.map (Ty.subst s)) (t.subst s) := by
  induction v generalizing e s with
  | arrow hk h => exact .arrow (LocalKinding.kind_subst hk env) (PointwiseSource.substitute_types h env)
  | all _ ih =>
    apply View.all
    rw [← shift_ctx]
    exact ih (lift_valid env)

private abbrev Reach d g b t := ∃ u, View b d g u ∧ Conv u t

private theorem use_all (reach : Reach d g body (.all k t)) (ha : HasKind d a k) :
    Reach d g body (instantiate t a) := by
  obtain ⟨u, v, cv⟩ := reach
  cases v with
  | arrow => exact False.elim (arrow_not_all cv)
  | all inner =>
    obtain ⟨rfl, bodies⟩ := all_parts cv
    have opened := inner.sub (single_valid ha)
    rw [reopen] at opened
    exact ⟨_, opened, LocalKinding.inst_congr bodies .refl⟩

private theorem reach (h : HasType d g m t) : ∀ body, m = .lam body → Reach d g body t := by
  induction h with
  | var => intro _ bad; cases bad
  | lam hk hb _ => rintro b eq; cases eq; exact ⟨_, .arrow hk hb, .refl⟩
  | app => intro _ bad; cases bad
  | gen _ ih =>
    intro b eq
    obtain ⟨u, v, cv⟩ := ih b eq
    exact ⟨_, .all v, .all cv⟩
  | inst _ hk ih => exact fun b eq => use_all (ih b eq) hk
  | conv _ cv _ ih =>
    intro b eq
    obtain ⟨u, v, cv'⟩ := ih b eq
    exact ⟨_, v, cv'.trans cv⟩

private theorem View.typing (v : View body d g t) : HasType d g (.lam body) t := by
  induction v with
  | arrow hk hb => exact .lam hk hb
  | all _ ih => exact .gen ih

/-! These wrappers expose the two shape facts used by clients without
exporting the private proof-level `View` representation. -/

theorem lambda_normal_shape (h : HasType d g (.lam m) t)
    (hn : ConversionNormal.BetaNormal t) :
    (∃ a b, t = .arr a b) ∨ ∃ k b, t = .all k b := by
  obtain ⟨u, v, cv⟩ := reach h m rfl
  obtain ⟨w, left, right⟩ := convJoin cv
  obtain rfl := ConversionNormal.normalStarEq hn right
  cases v with
  | arrow =>
    obtain ⟨a, b, root, _, _⟩ := TraceLowering.star_arrow left
    exact Or.inl ⟨a, b, root⟩
  | all =>
    obtain ⟨b, root, _⟩ := TraceLowering.star_all left
    exact Or.inr ⟨_, b, root⟩

theorem lambda_all (h : HasType d g (.lam m) (.all k b)) :
    HasType (k :: d) (g.map (Ty.rename Nat.succ)) (.lam m) b := by
  obtain ⟨u, v, cv⟩ := reach h m rfl
  cases v with
  | arrow => exact (arrow_not_all cv).elim
  | all inner =>
    obtain ⟨rfl, bodies⟩ := all_parts cv
    cases LocalKinding.proper h with
    | all hb => exact .conv inner.typing bodies hb

/-- Inverting a lambda at an arbitrary arrow also covers polymorphic domains. -/
theorem arrow_lambda (h : HasType d g (.lam m) (.arr a b)) :
    ∃ x y, HasType d (x :: g) m y ∧ Conv x a ∧ Conv y b := by
  obtain ⟨u, view, cv⟩ := reach h m rfl
  cases view with
  | all => exact (arrow_not_all cv.sym).elim
  | arrow _ body =>
    obtain ⟨_, l, r⟩ := convJoin cv
    obtain ⟨_, _, rfl, lx, ly⟩ := TraceLowering.star_arrow l
    obtain ⟨_, _, eq, rx, ry⟩ := TraceLowering.star_arrow r
    obtain ⟨rfl, rfl⟩ := Ty.arr.inj eq
    exact ⟨_, _, body, (starToConv lx).trans (starToConv rx).sym,
      (starToConv ly).trans (starToConv ry).sym⟩

/-- A lambda at any ordinary result has an arrow there. Its actual body
has the corresponding component types up to β-conversion. -/
theorem ordinary_lambda (h : HasType d g (.lam m) t) (ot : ObserverPairs.Ordinary t) :
    ∃ a b x y, t = .arr a b ∧ ObserverPairs.Ordinary a ∧ ObserverPairs.Ordinary b ∧
      HasType d (x :: g) m y ∧ Conv x a ∧ Conv y b := by
  obtain ⟨u, v, cv⟩ := reach h m rfl
  cases v with
  | all => exact (ObserverPairs.all_disjoint ot cv).elim
  | arrow _ hb =>
    obtain ⟨a,b,rfl,oa,ob,l,r⟩ := ObserverPairs.arrow_parts ot cv
    exact ⟨a,b,_,_,rfl,oa,ob,hb,l,r⟩

end FrontierResearch.Lowering.NormalInversion
