import TLCA12.ParameterPhase

/-! The fourth cell supplies the middle of one more layer.
Use the old right action on the initial fillings. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

namespace Table
variable (T : Table r i j) (s t : KSub [i] [i]) (f : Nat → Ty [i])

def extend (n : Nat) (x : Nat) : Ty [j] :=
  if x = n+1 then ((lhs n).read f).sub (T.read true true)
  else ((f x).sub t).sub (T.read false false)

theorem extend_ok (b : j.order ≤ r) (o : ∀ x, (f x).Fits r) (v : KSub.Fits r t)
    (x : Nat) : (T.extend t f n x).Fits r := by
  rw [extend]
  split
  · exact (Form.read.ok o _).sub (T.read_ok b _ _)
  · exact ((o _).sub v).sub (T.read_ok b _ _)

theorem meet (a : Ty [i]) :
    Ext (((a.sub t).sub (T.read false false)).sub (only (T.first s)))
      ((a.sub (T.read true true)).sub (only (T.second t))) := by
  have u := T.left_step s (a.sub t) false false
  simp only [phase,Bool.false_eq_true,↓reduceIte,Con.sub_id] at u
  exact u.trans (T.right_step t a true true).symm

theorem finish {a b : Ty [i]} (h : (a.sub s).Conv (b.sub t)) :
    Ext ((a.sub (T.read true true)).sub (only (T.first s)))
      (((b.sub t).sub (T.read false false)).sub (only (T.second t))) := by
  have v := T.right_step t (b.sub t) false false
  simp only [phase,Bool.false_eq_true,↓reduceIte,Con.sub_id] at v
  exact (T.left_step s a true true).trans
    (((ext_conv h).sub (T.read false true)).trans v.symm)

theorem wrapper (u : Pairs.Holds f s t (lhs n) (rhs n)) :
    Ext (((lhs (n+1)).read (T.extend t f n)).sub (only (T.first s)))
      (((rhs (n+1)).read (T.extend t f n)).sub (only (T.second t))) := by
  have h := reads (n := n) (f := T.extend t f n)
    (g := fun x => ((f x).sub t).sub (T.read false false))
    (fun x p => ite_eq_right (by omega : x ≠ n+1))
  simp only [lhs,rhs,Form.read,h.1,h.2,read_sub]
  rw [extend,ite_eq_left rfl,Con.sub,Con.sub]
  exact .arr (T.meet s t _) (T.finish s t u)

theorem double (T : Table r i j) (b : j.order ≤ r)
    (w : Equations [(lhs n,rhs n)] r [i]) :
    Equations [(lhs (n+1),rhs (n+1))] r [j] := by
  obtain ⟨f,s,t,d,o,u,v,c,h⟩ := w
  have a := d i List.mem_cons_self
  apply singleton_solution b (T.extend_ok t f (n := n) b o v)
    (T.first_ok a b u) (T.second_ok a b v) (T.commute c)
  intro l m q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp q)
  exact T.wrapper _ _ _ (h _ _ List.mem_cons_self)

end Table

end TLCA12.Offset.Pattern.Parameter.Arity
