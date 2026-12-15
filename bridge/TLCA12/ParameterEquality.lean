import TLCA12.ParameterWheel

/-! Every inequality that charged the final line must be tight.
In particular the two endpoint expressions are literally equal. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}

theorem line_pos {Γ : OCtx K} {u : Tm} {A : Ty K}
    (w : Written r Γ u A p) : 0 < p := by
  cases w <;> unfold line <;> omega

theorem only_var {A B : Ty K} (w : Written r [A] (.var 0) B p)
    (eq : p = header K + size A + size B + 2) : A = B := by
  have a : p = line [A] (.var 0) B := by
    simp only [line,Tm.nodes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [header] at eq
    omega
  cases w with
  | var h _ => exact Option.some.inj h
  | gen w _ | conv w _ _ | inst _ w _ =>
    have := line_pos w
    omega

structure Tight (n : Nat) (f : Nat → Ty K) (s : KSub K K) (p : Nat) : Prop where
  width : K.length = 2^n
  ground : Bounded 0 K
  bare : initial n f s = finalTy n f
  left : size ((lhs n).read f) + 1 = 2*2^n
  last : p = line [initial n f s] (.var 0) (finalTy n f)

theorem tight_bill (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p)
    (eq : total n f s p + n = 10*2^n + 5) : Tight n f s p := by
  have ge : 2^n ≤ K.length := by
    by_cases w : K.length < 2^n
    · have := penalty hn hr u w
      omega
    · omega
  have d := floor hn hr u
  have z : K.length ≤ header K := context_size K
  have q : K.length = 2^n := by omega
  have b : header K = K.length := by omega
  obtain ⟨a,_,i,j⟩ := Raw.lower hn hr u.use
  have l := final_line u.2.2.2
  have c := image_floor (actual hn u.use)
  rw [total,data] at eq
  change 2*2^n+1 ≤ size (initial n f s) at i
  change 2*2^n+1 ≤ size (finalTy n f) at j
  have y : p = header K + size (initial n f s) + size (finalTy n f) + 2 := by omega
  refine ⟨q,ground_header b,only_var u.2.2.2 y,?_,?_⟩
  · rw [left_size];omega
  · simp only [line,Tm.nodes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [header] at y
    omega

end TLCA12.Offset.Pattern.Parameter.Charge
