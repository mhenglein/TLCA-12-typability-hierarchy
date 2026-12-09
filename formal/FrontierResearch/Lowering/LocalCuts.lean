import FrontierResearch.Lowering.LocalClasses

/-! Remove an introduction followed by a type instantiation, across any
number of constructor conversions. Only the type proof changes. The subject
and its source judgment survive, even with open term assumptions. -/
namespace FrontierResearch.Lowering.LocalCuts

open Problem5 Problem5.Omega OmegaTrace LocalKinding LocalClasses LocalSubstitution LocalTrace
open ConversionCore ConversionKeys
open FiniteClients (oneSub)

def Certified (d : List Kind) (g : List Ty) (m : Term) (a : Ty) : Prop :=
  ∃ t : Trace d g m a, covered t

private theorem shifted_sub (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, ih, tySR, tyRS]; rfl

private theorem shift_cancel (g : List Ty) (a : Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (oneSub a)) = g := by
  induction g with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, ih, tySR]
    exact congrArg (List.cons · _) (tyIdentity x)

private theorem class_sub (c : InstanceClass d q b a) (v : Valid d e s) :
    InstanceClass e q (b.subst (liftSub s)) (a.subst s) := by
  cases c with
  | ordinary ok => exact .ordinary ok
  | uniform p hg eq =>
    apply InstanceClass.uniform p (kind_subst hg (lift_valid v))
    simpa only [Shared.Pattern.sub, Ty.subst, liftSub] using Rigid.raw_sub eq (liftSub s)

/-- The whole source class is closed under arbitrary kind-preserving
substitution. Domain restrictions of its existing term rules survive. -/
theorem certified_sub (t : Trace d g m a) (hc : covered t) (v : Valid d e s) :
    Certified e (g.map (Ty.subst s)) m (a.subst s) := by
  induction t generalizing e s with
  | @var g i a d h hk =>
    have look : (g.map (Ty.subst s))[i]? = some (a.subst s) := by simp [List.getElem?_map, h]
    exact ⟨Trace.var look (kind_subst hk v), True.intro⟩
  | lam ha _ ih =>
    obtain ⟨t, ht⟩ := ih hc v
    exact ⟨.lam (kind_subst ha v) t, ht⟩
  | app _ _ ih ia =>
    obtain ⟨f, hf⟩ := ih hc.1 v
    obtain ⟨a, ha⟩ := ia hc.2 v
    exact ⟨.app f a, hf, ha⟩
  | gen _ ih =>
    have cert := ih hc (lift_valid v)
    rw [shifted_sub] at cert
    obtain ⟨t, ht⟩ := cert
    exact ⟨.gen t, ht⟩
  | inst _ ha ih =>
    obtain ⟨t, ht⟩ := ih hc.1 v
    rw [instSub]
    exact ⟨.inst t (kind_subst ha v), ht, class_sub hc.2 v⟩
  | conv _ eq hb ih =>
    obtain ⟨t, ht⟩ := ih hc v
    exact ⟨.conv t (Rigid.raw_sub eq s) (kind_subst hb v), ht⟩

/-- A path records only term-typing conversions above an actual introduction.
An intermediate source type may have an arbitrary outer constructor. -/
inductive Through {d : List Kind} {g : List Ty} {m : Term} {q : Kind} {b : Ty}
    (body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b) : {z : Ty} → Trace d g m z → Prop where
  | gen : Through body (.gen body)
  | conv {v : Trace d g m x} (c : Conv x y) (hy : HasKind d y .star) :
      Through body v → Through body (.conv v c hy)

private theorem path_conv {body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b}
    {v : Trace d g m z} (p : Through body v) : Conv (.all q b) z := by
  induction p with
  | gen => exact .refl
  | conv eq _ _ ih => exact ih.trans eq

/-- These source trees can mix ordinary eliminations, repeated observations,
and arbitrarily shaped principal cuts of any kind. -/
inductive Ready : {d : List Kind} → {g : List Ty} → {m : Term} → {a : Ty} → Trace d g m a → Prop where
  | var {i : Nat} {ctx : List Ty} (h : ctx[i]? = some a) (hk : HasKind d a .star) : Ready (.var h hk)
  | lam (ha : HasKind d a .star) {t : Trace d (a :: g) m b} : Ready t → Ready (.lam ha t)
  | app {f : Trace d g m (.arr a b)} {u : Trace d g n a} : Ready f → Ready u → Ready (.app f u)
  | gen {g : List Ty} {t : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b} : Ready t → Ready (.gen t)
  | inst {t : Trace d g m (.all q b)} (ha : HasKind d a q) :
      Ready t → InstanceClass d q b a → Ready (.inst t ha)
  | conv {t : Trace d g m a} (eq : Conv a b) (hb : HasKind d b .star) :
      Ready t → Ready (.conv t eq hb)
  | cut {g : List Ty} {body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b} {v : Trace d g m (.all j c)}
      (p : Through body v) (ha : HasKind d a j) : Ready body → Ready (.inst v ha)

theorem remove_cuts (t : Trace d g m a) (ok : Ready t) : Certified d g m a := by
  induction ok with
  | var h hk => exact ⟨.var h hk, trivial⟩
  | lam ha _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.lam ha t, ht⟩
  | app _ _ ih ia => obtain ⟨f, hf⟩ := ih; obtain ⟨a, ha⟩ := ia; exact ⟨.app f a, hf, ha⟩
  | gen _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.gen t, ht⟩
  | inst ha _ inst ih => obtain ⟨t, ht⟩ := ih; exact ⟨.inst t ha, ht, inst⟩
  | conv eq hb _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.conv t eq hb, ht⟩
  | @cut q d m b j c a g body v p ha _ ih =>
    let hb := proper body.typing
    let hc := unAll (proper v.typing)
    have eq := (key_eq_iff (HasKind.all hb) (HasKind.all hc)).mpr (path_conv p)
    rw [key_all hb, key_all hc] at eq
    obtain ⟨rfl, same⟩ := Ty.all.inj eq
    obtain ⟨t, ht⟩ := ih
    have sub := certified_sub t ht (single_valid ha)
    rw [shift_cancel] at sub
    obtain ⟨s, hs⟩ := sub
    exact ⟨.conv s (inst_congr ((key_eq_iff hb hc).mp same) .refl) (kind_inst hc ha), hs⟩

theorem lower_ready (t : Trace d g m a) (ok : Ready t) (env : Env d g e) :
    F1.HasType (d.map LocalProjection.cut) e m (LocalProjection.project (proper t.typing)) := by
  obtain ⟨u, h⟩ := remove_cuts t ok
  exact lower u (covered_accepts u h) env

theorem ready_typable (t : Trace d g m a) (ok : Ready t) (wf : ∀ x ∈ g, HasKind d x .star) :
    F1.Typable m := by
  obtain ⟨u, h⟩ := remove_cuts t ok
  exact covered_typable u h wf

end FrontierResearch.Lowering.LocalCuts
