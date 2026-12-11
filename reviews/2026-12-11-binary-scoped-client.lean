import FrontierResearch.Lowering.QuantifiedBinaryFrame
import FrontierResearch.Lowering.ProperCut

/-! Independent client. One order-two source is called at two different closed
first-order types. Both calls use the same declaration with a genuinely
input-dependent universal in the result of each binary witness. -/
namespace BinaryScopedReview
open FrontierResearch FrontierResearch.Lowering Problem5 Problem5.Omega
open BinaryProbes QuantifiedBinaryFrame OpenObservations

private abbrev U := Rigid.unitTy
private abbrev dup (t : Ty) := Ty.arr t t
private abbrev V := dup U
private abbrev I := Ty.abs .star (.var 0)
private abbrev Hval := Ty.app (.var 0) I
private abbrev takeVal (t : Ty) := Ty.abs Rigid.unary (t.rename Nat.succ)
private abbrev request (t : Ty) := original quantified t t t t
private abbrev high := Ty.all Rigid.high (request Hval)
private abbrev shared := BinaryPresentation.declaration row

private theorem uKind : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem highValKind : HasKind [Rigid.high] Hval .star := .app (.var rfl) (.abs (.var rfl))
private theorem qKind : F1.HasKind d quantified Rigid.unary := quantified_kind

private theorem reqKind (kt : F1.HasKind [] t .star) : F1.HasKind [] (request t) .star := by
  have a := F1.HasKind.arr kt kt
  have o := F1.HasKind.app (qKind (d := [])) (F1.HasKind.arr a a)
  exact source_first_kind a kt a kt kt a kt a a kt a kt o o

private theorem actual (kt : F1.HasKind [] t .star) : HasType [] [high] (.var 0) (request t) := by
  have kt' := F1.Embedding.hasKind_embed kt
  have raw := (family highValKind highValKind highValKind highValKind
    (F1.Embedding.hasKind_embed qKind)).2.1
  have kh := LocalKinding.proper raw
  have takeKind : HasKind [] (takeVal t) Rigid.high :=
    .abs (ProducersSyntax.omega_rename kt' (fun {_ _} h => by simp at h))
  have inst := HasType.inst (HasType.var (i := 0) (g := [high]) rfl kh) takeKind
  let u := Ty.app (takeVal t) I
  have hu : Conv u t := by
    apply Conv.trans Conv.beta
    change Conv ((t.rename Nat.succ).subst (FiniteClients.oneSub I)) t
    rw [StateTransition.drop_rename]; exact .refl
  have hs := Conv.arr hu hu
  have ho := Conv.app (Conv.refl (a := quantified)) (Conv.arr hs hs)
  have diff := source_congr (a := (dup u,u)) (a' := (dup t,t)) (b := (dup u,u)) (b' := (dup t,t))
    (c := (u,dup u)) (c' := (t,dup t)) (d := (u,dup u)) (d' := (t,dup t))
    (p := (dup u,u)) (p' := (dup t,t)) (q := (dup u,u)) (q' := (dup t,t))
    hs hu hs hu hu hs hu hs hs hu hs hu ho ho
  exact .conv inst diff (F1.Embedding.hasKind_embed (reqKind kt))

example : F1.HasType [] [] (F1.Q010.numeral 1) shared ∧
    HasType [] [high] (.var 0) (request U) ∧ HasType [] [high] (.var 0) (request V) ∧
    F1.HasType [] [shared] (.var 0) (request U) ∧ F1.HasType [] [shared] (.var 0) (request V) := by
  have theoremAt := family highValKind highValKind highValKind highValKind (F1.Embedding.hasKind_embed qKind)
  have kv := F1.HasKind.arr uKind uKind
  exact ⟨theoremAt.1,actual uKind,actual kv,theoremAt.2.2 trivial (reqKind uKind) (actual uKind),
    theoremAt.2.2 trivial (reqKind kv) (actual kv)⟩

-- Neither exact request can supply the other. Their first operator probes
-- already differ, before the convertible quantified result is inspected.
example : (¬ HasType [] [request U] (.var 0) (request V)) ∧
    ¬ HasType [] [request V] (.var 0) (request U) := by
  let first (t : Ty) := BinaryProbes.eval (.var 0) ((dup t).rename Nat.succ,t.rename Nat.succ)
  have apart : ¬ Conv (request U) (request V) := by
    intro eq
    have op := (RigidAtoms.conv_arr_parts eq).1
    have input := (RigidAtoms.conv_arr_parts (NormalInversion.all_parts op).2).1
    have probe : Conv (first U) (first V) := (RigidAtoms.conv_arr_parts input).1
    exact (by decide : first U ≠ first V) (ObserverPairs.same_normal
      ((ConversionKeys.isNormal_iff _).1 (by decide))
      ((ConversionKeys.isNormal_iff _).1 (by decide)) probe)
  exact ⟨fun h => apart (SharedLookupExamples.arrow_lookup h),
    fun h => apart (SharedLookupExamples.arrow_lookup h).sym⟩

-- Asking one identical operator probe to return both U and U → U makes
-- the whole source untypable. This tests the forward direction of C115.
example : ¬ HasType [] [] (F1.Q010.numeral 1)
    (source (U,U) (U,U) (U,U) (U,U) (U,U) (U,U) U V) := by
  intro originalTyping
  obtain ⟨_,_,_,_,_,_,atU,atV⟩ := BinaryProbes.observations originalTyping
  have cv : Conv U V := atU.sym.trans atV
  exact (by decide : U ≠ V) (ObserverPairs.same_normal
    ((ConversionKeys.isNormal_iff _).1 (by decide))
    ((ConversionKeys.isNormal_iff _).1 (by decide)) cv)

-- A proper type can escape two local binders even when it has a binder of its own.
-- Touching either intervening binder changes the decision.
example : ProperCut.movable 2 (.all .star (.arr (.var 0) (.var 3))) = true ∧
    ProperCut.movable 2 (.all .star (.arr (.var 0) (.var 2))) = false := by decide

-- Kinding also matters: an independent constructor of unary kind is never a proper cut.
example : ProperCut.eligible [.star] [Rigid.unary] (.var 1) = false ∧
    ProperCut.eligible [.star] [.star] (.var 1) = true := by decide

end BinaryScopedReview
