import FrontierResearch.Lowering.SaturatedCalls

namespace MixedCallsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open SaturatedCalls

private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U (.arr U U)
private abbrev bot := FreeHeadLowering.bottom
private abbrev I := Term.identity
private abbrev K := Term.kestrel
private abbrev partialK := Ty.all .star (.arr (.var 0) U)
private abbrev altK := Ty.arr U partialK
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem identityU : F1.HasType d g I U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private theorem identityV : F1.HasType d g I V := .lam ku (.inst (.var rfl ku) ku)
private theorem kestrelAlt : F1.HasType d g K altK :=
  .lam ku (.gen (.lam (.var rfl) (.var (i := 1) rfl ku)))

-- h (x I) x: the second x is bare, after an earlier argument to h.
private abbrev body := Term.app (.app (.var 1) (.app (.var 0) I)) (.var 0)

example : allApplied 0 body = false := by decide
example : Mixed.check 0 body = true := by decide
-- A new binder shifts both the free h and the supplied x.
example : Mixed.check 0 (.lam (.app (.app (.var 2) (.var 1)) (.app (.var 1) (.var 0)))) = true := by decide
-- The function here is the local lambda parameter.
example : Mixed.check 0 (.lam (.app (.var 0) (.var 1))) = false := by decide
example : Mixed.check 0 (.app (.var 0) (.var 0)) = false := by decide

private theorem consume (u : F1.HasType d [bot] v a) (hw : F1.HasType d [bot] w b)
    (kt : F1.HasKind d t .star) : F1.HasType d [bot] (.app (.app (.var 0) v) w) t := by
  exact .app (.app (.inst (.var (a := bot) rfl (.all (.var rfl)))
    (.arr (F1.Boundary.typing_is_proper u) (.arr (F1.Boundary.typing_is_proper hw) kt))) u) hw

private theorem iReduct (kt : F1.HasKind d t .star) :
    F1.HasType d [bot] (Subject.inst body I) t :=
  consume (.app (.inst identityU ku) identityU) identityV kt

private theorem kReduct (kt : F1.HasKind d t .star) :
    F1.HasType d [bot] (Subject.inst body K) t :=
  consume (.app kestrelAlt identityU) kestrelAlt kt

-- Before restoration the bare values have types that their usual declarations cannot supply.
example : F1.HasType [] [bot] (.app (.lam body) I) U :=
  (Mixed.exact_iff (n := 1) (vs := []) .identity ((Mixed.check_iff 0 body).mp (by decide))).mpr (iReduct ku)

example : F1.HasType [] [bot] (Splice.apps (.app (.lam body) K) [I]) U := by
  apply (Mixed.exact_iff (n := 1) (vs := [I]) .kestrel ((Mixed.check_iff 0 body).mp (by decide))).mpr
  exact .app (kReduct (.arr ku ku)) identityU

example : F1.HasType [] [bot] (.app (.lam body) I) (.all .star U) := by
  apply (Mixed.exact_iff (n := 1) (vs := []) .identity ((Mixed.check_iff 0 body).mp (by decide))).mpr
  exact .gen (iReduct (d := [.star]) ku)

example (s : Supplier) (vs : List Term) : ¬ CriticalHead.Critical (Splice.apps (.app (.lam body) s.term) vs) :=
  Mixed.never_critical s ((Mixed.check_iff 0 body).mp (by decide)) vs

end MixedCallsReview
