import FrontierResearch.Lowering.HeadResultPath

namespace Q139PathClient

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open Subject CriticalDemands ConversionCore ConversionNormal
open FrontierResearch.Lowering.HeadResultPath

private abbrev bot := FreeHeadLowering.bottom

private theorem bot_kind : F1.HasKind [] bot .star := .all (.var rfl)

private def duplicatedBody : Term :=
  .app (.var 1) (.app (.var 0) (.var 0))

private theorem id_typed : F1.Typable Term.identity :=
  ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩

private theorem ku : F1.HasKind [] (Rigid.unitTy) .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem id_at_u : F1.HasType [] [bot] Term.identity Rigid.unitTy := by
  exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem duplicated_typed :
    F1.HasType [] [bot] (.app (.lam duplicatedBody) Term.identity) bot := by
  have x : F1.HasType [] [Rigid.unitTy, bot] (.var 0) Rigid.unitTy :=
    .var rfl ku
  have xx : F1.HasType [] [Rigid.unitTy, bot]
      (.app (.var 0) (.var 0)) Rigid.unitTy :=
    .app (.inst x ku) x
  have h : F1.HasType [] [Rigid.unitTy, bot] (.var 1) bot := .var rfl bot_kind
  have htype : F1.HasType [] [Rigid.unitTy, bot] (.var 1)
      (.arr Rigid.unitTy bot) := .inst h (.arr ku bot_kind)
  have body : F1.HasType [] [Rigid.unitTy, bot] duplicatedBody bot := .app htype xx
  exact .app (.lam ku body) id_at_u

private theorem duplicated_typable :
    F1.Typable (.app (.lam duplicatedBody) Term.identity) :=
  ⟨[], [bot], bot, trivial, (by
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact bot_kind), duplicated_typed⟩

private theorem duplicated_path :
    FreePath 0 (.app (.lam duplicatedBody) Term.identity) :=
  .beta (.app (.outer (k := 1) (i := 1) (by omega)))

example : FreeOperand.AtBottom (.app (.lam duplicatedBody) Term.identity) :=
  FreePath.at_bottom duplicated_path duplicated_typable

private def trailing : Term :=
  .app (.app (.app (.lam duplicatedBody) Term.identity) Term.identity) Term.identity

private theorem trailing_path : FreePath 0 trailing := by
  exact .app (.app duplicated_path)

private theorem trailing_typable : F1.Typable trailing := by
  let root : Term := .app (.lam duplicatedBody) Term.identity
  let n := SingleRedex.freeWidth root
  obtain ⟨old, hroot⟩ := CriticalHead.common_context (n := n) duplicated_typable
    (Nat.le_refl _)
  have hroot' : F1.HasType [] (CriticalDemands.context n) root old := by
    simpa [CriticalDemands.context, FreeHeadLowering.bottom] using hroot
  have ku' : F1.HasKind [] Rigid.unitTy .star := ku
  have rootTy : F1.HasType [] (CriticalDemands.context n) root
      (.arr Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy)) :=
    by
      simpa [root] using
        (FreePath.retype (pre := []) (n := n) (m := root)
          duplicated_path hroot' (.arr ku' (.arr ku' ku')))
  have idU : F1.HasType [] (CriticalDemands.context n) Term.identity Rigid.unitTy := by
    exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have first : F1.HasType [] (CriticalDemands.context n)
      (.app root Term.identity) (.arr Rigid.unitTy Rigid.unitTy) :=
    .app rootTy idU
  have second : F1.HasType [] (CriticalDemands.context n)
      (.app (.app root Term.identity) Term.identity) Rigid.unitTy :=
    .app first idU
  exact ⟨[], CriticalDemands.context n, Rigid.unitTy, trivial, (by
    intro t ht
    have ht' : t ∈ List.replicate n bot := by
      simpa [CriticalDemands.context] using ht
    exact (List.mem_replicate.mp ht').2 ▸ bot_kind),
    by simpa [root, trailing] using second⟩

example : FreeOperand.AtBottom trailing :=
  FreePath.at_bottom trailing_path trailing_typable

example : ∃ n, Steps trailing n ∧
    FreeHeadLowering.freeHead 0 n = true :=
  FreePath.to_free trailing_path

example : FreeOperand.AtBottom (.app (.lam duplicatedBody) Term.identity) :=
  HeadResultPath.root_free_body (b := duplicatedBody) (u := Term.identity)
    (by decide) duplicated_typable

end Q139PathClient
