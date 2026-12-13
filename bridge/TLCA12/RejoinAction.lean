import TLCA12.RejoinTable
import TLCA12.RejoinLoop

/-! Realize every relevant path by a type whose first letter
removes one step. A conflict forces one chosen type to be
the arrow from the other to I, even if paths meet again. -/
namespace TLCA12.Offset.Rejoin
open FomegaCollapse Scheme

variable {K : List Kind} {A : Con K .star} {r : Nat}

theorem wrap_sub (n : Nat) (s : KSub K K) :
    (wrap n A).sub s = wrap n (A.sub s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrap,Con.sub,ih]; rfl

theorem wrap_add (n m : Nat) (A : Con K .star) : wrap n (wrap m A) = wrap (m+n) A := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrap,ih]; rfl

namespace Fork
variable {X : Type} {D : Alphabet X} {a b : X}
  {f : Fork X} {ws : List (List X)} {n : Nat} {w : List X}

noncomputable def code (f : Fork X) (ws : List (List X)) (n : Nat) (w : List X) :
    Con (f.ctx ws) .star :=
  wrap (2*n+1 - f.level w) (f.atom ws (f.Linked w))

theorem code_fits (w : List X) : (f.code ws n w).Fits r := wrap_fits _ (atomFits _)

theorem zero (f : Fork X) (ws : List (List X)) (n : Nat) :
    f.code ws n [] = wrap (2*n+1) (Fan.name _) := by rw [code,base,root,Nat.sub_zero]

theorem force (p : List X) (h : f.level (p ++ f.right) ≤ 2*n+1) :
    f.code ws n (p ++ f.left) = .arr (f.code ws n (p ++ f.right)) (Fan.name _) := by
  have e := f.unit p
  have sz : 2*n+1 - f.level (p ++ f.left) = 2*n+1 - f.level (p ++ f.right) + 1 := by omega
  rw [code,code,sz,wrap,sameClass (Linked.pair p)]

private noncomputable def output (f : Fork X) (ws : List (List X)) (c : X)
    (q : List X → Prop) : Con (f.ctx ws) .star :=
  wrap (f.next c q).1 (f.atom ws (f.next c q).2)

private noncomputable def op (f : Fork X) (ws : List (List X)) (c : X) :
    KSub (f.ctx ws) (f.ctx ws) := row (f.output ws c) (f.keys ws)

private theorem one (c : X) (h : Known ws (c::w)) (sz : f.level (c::w) ≤ 2*n+1) :
    (f.code ws n (c::w)).sub (f.op ws c) = f.code ws n w := by
  have hle := f.mono c w
  rw [code,wrap_sub,op,lookup h,output,next_eq,wrap_add,code]
  congr 1
  simp only
  omega

variable [DecidableEq X]

noncomputable def action (f : Fork X) (ws : List (List X)) (dep : D.dep a b) (r : Nat) :
    Action D r (f.ctx ws) where
  op c := if c = a ∨ c = b then f.op ws c else KSub.identity
  fits c := by
    split
    · exact rowFits _ (fun _ => wrap_fits _ (atomFits _)) _
    · exact fun ⦃_⦄ _ h => h
  swap c d e := by
    intro T
    split <;> split
    · rename_i k h
      exfalso
      apply e
      rcases h with rfl | rfl <;> rcases k with k | k <;> subst d
      · exact D.same _
      · exact dep
      · exact D.flip dep
      · exact D.same _
    all_goals simp only [Con.sub_id]; exact .refl _

theorem peel (dep : D.dep a b) (bound : ∀ u, Known ws u → f.level u ≤ 2*n+1)
    (u : List X) (h : Known ws (watch a b u ++ w)) :
    (f.action ws dep r).run u (f.code ws n (watch a b u ++ w)) = f.code ws n w := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [Action.run]
    have step : watch a b (c::u) =
        if c = a ∨ c = b then c::watch a b u else watch a b u := by
      simp [watch,List.filter_cons]
    rw [step] at h ⊢
    by_cases m : c = a ∨ c = b
    · rw [ite_eq_left m,List.cons_append] at h ⊢
      have eq : (f.action ws dep r).op c = f.op ws c := ite_eq_left m
      rw [eq,one _ h (bound _ h)]
      exact ih h.tail
    · rw [ite_eq_right m] at h ⊢
      have eq : (f.action ws dep r).op c = KSub.identity := ite_eq_right m
      rw [eq,Con.sub_id]
      exact ih h

end Fork
end TLCA12.Offset.Rejoin
