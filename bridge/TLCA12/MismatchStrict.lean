import TLCA12.MismatchDouble
import TLCA12.WalkNormalPair
import TLCA12.CyclicCriterion

/-! The variable test lies strictly between ordinary sharing and
unconstrained typing. Neither gap requires a redex or a higher order. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse Scheme Return Network

variable {X : Type} {D : Alphabet X} {u v : List X} {r : Nat}

def test := Tm.ap (Fold.left (.var 0)) (Fold.left (.var 0))
def bad := Fold.pair Fan.delta test

theorem bad_normal : bad.Normal := by
  apply Fold.pair_normal
  · simp [Fan.delta,Tm.Normal]
  · simp [test,Fold.left,Tm.Normal]

theorem bad_typable (r : Nat) : Ordinary r 1 bad := by
  let B := bot []
  have b : B.Fits r := botFits
  have z : Ranked r [B] (.var 0) B := .var rfl b
  have p : Ranked r [B] (Fold.left (.var 0)) B :=
    Fold.left_typed b b (.inst (Fold.pairTy B B) z (Fold.pair_fits b b))
  have a : Ranked r [B] test B := .ap (.inst (.arr B B) p ⟨b,b⟩) p
  have d : Ranked r [B] Fan.delta (.arr (Fan.name []) (Fan.name [])) :=
    (Fan.duplicate [] r).rename Nat.succ (by simp)
  exact ⟨[],[B],_,rfl,Fold.pair_typed d a⟩

private theorem first : Steps (Fold.left bad) Fan.delta := by
  have one : Steps (Fold.left bad)
      (.ap (.ap (.lam (.lam (.var 1))) Fan.delta) test) :=
    Steps.beta (.lam (.lam (.var 1)))
      (.ap (.ap (.var 0) Fan.delta) (test.ren Nat.succ))
  have two : Steps (.ap (.lam (.lam (.var 1))) Fan.delta) (.lam Fan.delta) :=
    Steps.beta Fan.delta (.lam (.var 1))
  exact one.trans ((Steps.ap two (.refl test)).trans (Steps.beta test Fan.delta))

theorem bad_impossible : ¬ Sol D r u v bad := by
  intro h
  obtain ⟨K,S,A,B,_,body,edge⟩ := sol_iff.mp h
  obtain ⟨_,_,_,a,_⟩ := Fold.pair_split body
  have take := changeInput edge (act a S v)
  have give := act body S u
  have self := take.cut (fun _ => bad) (Δ := [S.run u B]) (by
    intro i T e _
    cases i with
    | zero => cases e; exact give
    | succ i => simp at e)
  have loop := (Steps.ap first first).ranked self
  apply Fan.noLoop
  exact Ranked.unrename Nat.succ loop (by simp)

theorem no_schedule [DecidableEq X] (inc : ¬ Compatible D u v) :
    ¬ Schedulable D (loop u v) := by
  rintro ⟨s,h⟩
  obtain ⟨w,z,a,b⟩ := h () () List.mem_cons_self
  have eq : Same D (u ++ w) ((v ++ w) ++ z) := b.trans (a.post z)
  rw [List.append_assoc] at eq
  exact inc (overlap eq)

theorem strict_sharing [DecidableEq X] (inc : ¬ Compatible D u v) :
    Cyclic.Counter D (loop u v) :=
  Cyclic.failure ⟨[()],by simp,by simp⟩ ⟨[()],by simp,by simp⟩ (no_schedule inc)

end TLCA12.Offset.Mismatch
