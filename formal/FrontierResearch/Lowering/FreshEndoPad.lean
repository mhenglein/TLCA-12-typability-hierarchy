import FrontierResearch.Lowering.VacuousPrefix

/-! Insert unused type binders throughout a derivation, even inside constructor
applications. The choices are uniform within a proof, not across different inputs. -/
namespace FrontierResearch.Lowering.FreshEndoPad
open Problem5 Problem5.Omega ConversionNormal FiniteClients BinderMaps OpenObservations
open VacuousPrefix (wrap)

structure Plan where
  endpoint : List Kind
  inner : Kind → List Kind
  outer : Kind → List Kind
  ep : F1.FirstContext endpoint
  inside : ∀ k, F1.FirstContext (inner k)
  outside : ∀ k, F1.FirstContext (outer k)

/-- Each original universal keeps its dependency. The extra variables are unused. -/
def tr (p : Plan) : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (wrap p.endpoint (tr p a)) (wrap p.endpoint (tr p b))
  | .all k a => wrap (p.outer k) (.all k (wrap (p.inner k) (tr p a)))
  | .abs k a => .abs k (tr p a)
  | .app f a => .app (tr p f) (tr p a)

def slot (p : Plan) (a : Ty) := wrap p.endpoint (tr p a)

private theorem wr (ks : List Kind) (a : Ty) (r : Nat → Nat) :
    (wrap ks a).rename r = wrap ks (a.rename r) := by
  simpa only [substVarRename] using VacuousPrefix.subst ks a (fun i => .var (r i))

theorem ren (p : Plan) (a : Ty) (r : Nat → Nat) :
    tr p (a.rename r) = (tr p a).rename r := by
  induction a generalizing r <;> simp only [Ty.rename,tr,wr, *]

private theorem lift (p : Plan) (s : Nat → Ty) :
    (fun i => tr p (liftSub s i)) = liftSub (fun i => tr p (s i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ren p (s i) Nat.succ

theorem sub (p : Plan) (a : Ty) (s : Nat → Ty) :
    tr p (a.subst s) = (tr p a).subst (fun i => tr p (s i)) := by
  induction a generalizing s <;> simp only [Ty.subst,tr,VacuousPrefix.subst,lift, *]

theorem inst (p : Plan) (a b : Ty) :
    tr p (instantiate a b) = instantiate (tr p a) (tr p b) := by
  unfold instantiate
  rw [sub]
  congr 1
  funext i
  cases i <;> rfl

private theorem wc (qs : List Kind) (h : Conv a b) : Conv (wrap qs a) (wrap qs b) := by
  unfold wrap
  rw [shift_eq,shift_eq]
  exact quantify_conv _ (convRename h _)

theorem conv (p : Plan) (h : Conv a b) : Conv (tr p a) (tr p b) := by
  induction h with
  | refl => exact .refl
  | sym _ ih => exact .sym ih
  | trans _ _ l r => exact .trans l r
  | beta => rw [inst]; exact .beta
  | arr _ _ l r => exact .arr (wc _ l) (wc _ r)
  | all _ ih => exact wc _ (.all (wc _ ih))
  | abs _ ih => exact .abs ih
  | app _ _ l r => exact .app l r

theorem kind (p : Plan) (h : F1.HasKind d a k) : F1.HasKind d (tr p a) k := by
  induction h with
  | var l => exact .var l
  | arr _ _ l r => exact .arr (VacuousPrefix.kind _ p.ep l) (VacuousPrefix.kind _ p.ep r)
  | @all q _ _ _ _ ih =>
    exact VacuousPrefix.kind _ (p.outside q) (.all (VacuousPrefix.kind _ (p.inside q) ih))
  | abs _ ih => exact .abs ih
  | app _ _ l r => exact .app l r

private theorem shift (p : Plan) (g : List Ty) :
    (g.map (Ty.rename Nat.succ)).map (slot p) =
      (g.map (slot p)).map (Ty.rename Nat.succ) := by
  simp only [List.map_map]
  congr 1
  funext t
  simp only [Function.comp_apply,slot,wr,ren]

/-- No normality or closedness hypothesis. The changed declarations are shared. -/
theorem typing (p : Plan) (h : F1.HasType d g m a) :
    F1.HasType d (g.map (slot p)) m (tr p a) := by
  induction h with
  | var l k =>
    exact VacuousPrefix.remove _ p.ep (kind p k)
      (.var (Finite.map_getElem? (slot p) l) (VacuousPrefix.kind _ p.ep (kind p k)))
  | lam k _ ih =>
    exact .lam (VacuousPrefix.kind _ p.ep (kind p k)) (VacuousPrefix.add _ p.ep ih)
  | app f _ l r =>
    have result := F1.Boundary.typing_is_proper f
    cases result with
    | arr _ kb =>
      exact VacuousPrefix.remove _ p.ep (kind p kb) (.app l (VacuousPrefix.add _ p.ep r))
  | @gen q _ _ _ _ _ _ ih =>
    rw [shift] at ih
    exact VacuousPrefix.add _ (p.outside q) (.gen (VacuousPrefix.add _ (p.inside q) ih))
  | @inst d g m q b a old arg ih =>
    have hq := F1.Boundary.typing_is_proper old
    cases hq with
    | all body =>
      have exposed := VacuousPrefix.remove _ (p.outside q)
        (.all (VacuousPrefix.kind _ (p.inside q) (kind p body))) ih
      have applied := F1.HasType.inst exposed (kind p arg)
      unfold instantiate at applied
      rw [VacuousPrefix.subst] at applied
      rw [inst]
      exact VacuousPrefix.remove _ (p.inside q)
        (F1.Boundary.kind_instantiate (kind p body) (kind p arg)) applied
  | conv _ c k ih =>
    have kb := kind p k
    exact .conv ih (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper ih) kb
      (conv p (F1.Embedding.conv_embed c))) kb

theorem endo (p : Plan) (h : F1.HasType [] [] m (.arr a a)) :
    F1.HasType [] [] m (.arr (slot p a) (slot p a)) := typing p h

end FrontierResearch.Lowering.FreshEndoPad
