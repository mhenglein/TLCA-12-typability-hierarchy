import FrontierResearch.Lowering.BatchBody
import FrontierResearch.Lowering.NestSpec

/-!
Results for the mixed declaration used by the nested-call experiments.

The first three lemmas expose the result shape produced by the existing
BatchBody analysis. The Once hypotheses are explicit so callers can split on
the direct-call branch. The root-call refinements expose the exact result
constructor needed by the repeated-call invariant.
-/
namespace FrontierResearch.Lowering.MixResults

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec

theorem fixed_direct (ret : Returns v) (act : Active v) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) (once : Once 0 b) :
    F1.HasType [] (context n) (.lam b) (.all .star (.arr fixed (.var 0))) := by
  rcases once with ⟨q, rfl⟩
  exact BatchBody.precise_fixed_root ret act nf width lim

theorem mixed_direct (ret : Returns v) (act : Active u) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (one : Limits v 0 b) (args : Limits u 0 b)
    (once : Once 0 b) :
    ∃ t, F1.HasType [] (context n) (.lam b)
      (.all unary (.all unary (.arr mixed (.app (.var 1) t)))) := by
  rcases once with ⟨q, rfl⟩
  exact (BatchBody.precise_mixed_root ret act nf width one args)

theorem mixed_under (ret : Returns v) (act : Active u) (nf : redexes (.lam c) = 0)
    (width : freeWidth (.lam c) ≤ n+1) (one : Limits v 1 c) (args : Limits u 1 c)
    (once : Once 1 c) :
    ∃ t, F1.HasType [] (context n) (.lam (.lam c))
      (.all unary (.all unary (.arr mixed (.arr bottom (.app (.var 1) t))))) := by
  exact BatchBody.precise_mixed_under ret act nf width one args once

private abbrev K := Ty.abs .star bottom
private abbrev A := Ty.var 0
private abbrev J := Ty.abs .star A

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem mono_step
    (fn : F1.HasType [] g f
      (.all unary (.all unary (.arr mixed (.app (.var 1) t)))))
    (h : F1.HasType [] g m (.arr bottom bottom)) :
    F1.HasType [] g (.app f m) bottom := by
  have head := F1.HasType.inst (F1.HasType.inst fn
    (show F1.HasKind [] K unary from .abs kb))
    (show F1.HasKind [] J unary from .abs (.var rfl))
  have lift := F1Abstraction.type_subst (e := [.star])
    (s := fun i => .var (Nat.succ i)) h (by simp)
  have eq : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun a => ConversionNormal.substVarRename a Nat.succ
  rw [eq] at lift
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kj : F1.HasKind [.star] (.app J A) .star :=
    .app (.abs (.var rfl)) ka
  have cv : F1.Conv [] .star
      (.all .star (.arr bottom bottom))
      (.all .star (.arr (.app K A) (.app K (.app J A)))) :=
    .all (.arr (.sym (.beta kb ka kb))
      (.sym (.beta kb kj kb)))
  have arg := F1.HasType.conv (.gen lift) cv (F1.conv_wellKinded cv).2
  have call := F1.HasType.app head arg
  have take {s} (res : F1.HasType [] g (.app f m) (.app K s)) :
      F1.HasType [] g (.app f m) bottom := by
    cases F1.Boundary.typing_is_proper res with
    | app _ ks => exact .conv res (.beta kb ks kb) kb
  exact take call

private theorem mono_step_arr
    (fn : F1.HasType [] g f
      (.all unary (.all unary (.arr mixed (.arr bottom (.app (.var 1) t))))))
    (h : F1.HasType [] g m (.arr bottom bottom)) :
    F1.HasType [] g (.app f m) (.arr bottom bottom) := by
  have head := F1.HasType.inst (F1.HasType.inst fn
    (show F1.HasKind [] K unary from .abs kb))
    (show F1.HasKind [] J unary from .abs (.var rfl))
  have lift := F1Abstraction.type_subst (e := [.star])
    (s := fun i => .var (Nat.succ i)) h (by simp)
  have eq : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun a => ConversionNormal.substVarRename a Nat.succ
  rw [eq] at lift
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kj : F1.HasKind [.star] (.app J A) .star :=
    .app (.abs (.var rfl)) ka
  have cv : F1.Conv [] .star
      (.all .star (.arr bottom bottom))
      (.all .star (.arr (.app K A) (.app K (.app J A)))) :=
    .all (.arr (.sym (.beta kb ka kb))
      (.sym (.beta kb kj kb)))
  have arg := F1.HasType.conv (.gen lift) cv (F1.conv_wellKinded cv).2
  have call := F1.HasType.app head arg
  simp [Ty.subst, liftSub, K, J, A] at call
  let q := Ty.subst (fun | 0 => J | n+1 => .var n)
    (Ty.subst (liftSub (fun | 0 => K | n+1 => .var n)) t)
  change F1.HasType [] g (.app f m) (.arr bottom (.app K q)) at call
  have kq : F1.HasKind [] q .star := by
    cases F1.Boundary.typing_is_proper call with
    | arr _ tail =>
      cases tail with
      | app _ arg => exact arg
  exact F1.HasType.conv call
    (.arr (.refl kb) (.beta kb kq kb)) (.arr kb kb)

theorem mono_all {r : Ty} (h : F1.HasType [] (context n) m (.arr bottom bottom))
    (shape : (∃ t, r = .app (.var 1) t) ∨
      ∃ t, r = .arr bottom (.app (.var 1) t)) :
    NestSpec.Iterates n (.all unary (.all unary (.arr mixed r))) m := by
  intro f fn k
  refine NestSpec.iterate
    (fun z => F1.HasType [] (.all unary (.all unary (.arr mixed r)) :: context n)
      z (.arr bottom bottom))
    (SubjectPreservation.typing_weaken_head h _) ?_ k
  intro z hz
  refine ?_
  rcases shape with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have out := mono_step fn hz
    exact ⟨.inst out (.arr kb kb), _, out⟩
  · have out := mono_step_arr fn hz
    exact ⟨out, _, out⟩

end FrontierResearch.Lowering.MixResults
