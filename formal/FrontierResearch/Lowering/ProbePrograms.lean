import FrontierResearch.Lowering.ProbeSharing
import FrontierResearch.Lowering.IdentityClientTraces

/-! Use the fixed inner prefix directly on the source client proof.
The source declaration may be open. It can change under a type binder,
but its inner kind list does not. -/
namespace FrontierResearch.Lowering.ProbePrograms
open Problem5 Problem5.Omega CallDichotomy ArrowPrefixes DomainProbe ProbeRequests
open CriticalDemands
open FreeHeadLowering (bottom)
open OmegaTrace IdentityClientTraces

theorem demands {v : Trace d g b t} (cover : Covered i v xs)
    (first : F1.FirstContext d) (slot : g[i]? = some p) (shape : Form (Pair r) p) :
    ∀ a ∈ xs, Request r [] a := by
  induction cover generalizing p with
  | @use d _ _ _ tr kt =>
    intro a mem
    obtain rfl := List.mem_singleton.mp mem
    have req := ProbeReflection.extract kt (shape.lookup (pair_stable r) slot tr.typing)
    exact ProbeReflection.close_request d first (by simpa using req)
  | var => simp
  | lam _ _ _ ih => exact ih first slot shape
  | app _ _ l u =>
    intro a mem
    exact (List.mem_append.mp mem).elim (l first slot shape a) (u first slot shape a)
  | gen _ ih =>
    apply ih ⟨inferInstance,first⟩ (Finite.map_getElem? _ slot)
    rw [← ConversionNormal.substVarRename]
    exact shape.sub (pair_stable r) _
  | inst _ _ _ ih => exact ih first slot shape
  | conv _ _ _ _ ih => exact ih first slot shape

-- Keep local declarations unchanged and allow a free variable
-- to be instantiated at the exact type required by the old proof.
private theorem replace {e : List Ty} (h : F1.HasType d g m t)
    (keep : ∀ {i : Nat} {a : Ty}, g[i]? = some a → e[i]? = some a ∨ e[i]? = some bottom) :
    F1.HasType d e m t := by
  induction h generalizing e with
  | var pos k =>
    rcases keep pos with ok | fresh
    · exact .var ok k
    · exact F1.HasType.inst (b := .var 0) (.var fresh (.all (.var rfl))) k
  | lam k _ ih =>
    apply F1.HasType.lam k
    apply ih
    intro i a pos
    cases i with
    | zero => exact .inl pos
    | succ i => exact keep pos
  | app _ _ l u => exact .app (l keep) (u keep)
  | gen _ ih =>
    apply F1.HasType.gen
    apply ih
    intro i a pos
    rw [List.getElem?_map] at pos
    obtain ⟨b,hit,rfl⟩ := Option.map_eq_some_iff.mp pos
    rcases keep hit with eq | fresh
    · exact .inl (Finite.map_getElem? _ eq)
    · exact .inr (Finite.map_getElem? _ fresh)
  | inst _ k ih => exact .inst (ih keep) k
  | conv _ eq k ih => exact .conv (ih keep) eq k

/-- Keep the raw application and the exact result. No first-order
typing of the reduct or closedness of the source declaration is assumed. -/
theorem program (src : HasType d g subject p) (wf : ∀ a ∈ g, HasKind d a .star)
    (v : Trace d (p :: g) b t) (cover : Covered 0 v xs) (first : F1.FirstContext d) :
    HasType d g (.app (.lam b) subject) t ∧
      F1.HasType d (context g.length) (.app (.lam b) subject) t := by
  refine ⟨.app (.lam (LocalKinding.proper src) v.typing) src,?_⟩
  obtain ⟨r,shape⟩ := ArrowPrefixes.fix (ProbePrefixes.result src wf)
  have all := demands cover first (p := p) rfl shape
  have enough : 1 ≤ g.length := SingleRedex.source_scope src
  obtain ⟨q,prod,use⟩ := (ProbeSharing.common_iff enough).mpr ⟨r,all⟩
  have kq := F1.Boundary.typing_is_proper prod
  have body : F1.HasType d (q :: g) b t := IdentityClientTraces.replay cover kq first rfl
    (fun {j a} ne hit => by
      cases j with
      | zero => exact (ne rfl).elim
      | succ j => exact hit) use
  have arg : F1.HasType d (context g.length) subject q := by
    have sub := F1Abstraction.type_subst prod (e := d) (s := Ty.var) (by simp)
    simpa only [ConversionCore.tyIdentity,show Ty.subst Ty.var = id from
      funext ConversionCore.tyIdentity,List.map_id_fun,id_eq] using sub
  apply F1.HasType.app _ arg
  apply replace (F1.HasType.lam (Shared.closed_kind kq) body)
  intro i a hit
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  exact .inr (by simp [context,bound])

end FrontierResearch.Lowering.ProbePrograms
