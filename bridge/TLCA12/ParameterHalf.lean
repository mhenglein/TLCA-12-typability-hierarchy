import TLCA12.ParameterFixed
import TLCA12.ParameterHierarchy

/-! Transport a one-action solution and take a square root on the
encoded image. The right-hand reading never moves. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

variable {X : Type} {ps : Pairs X}

theorem fixed_solution {f : X → Ty [i]} {s : Con [i] i} (lo : i.order ≤ r)
    (ok : ∀ x, (f x).Fits r) (hs : s.Fits r)
    (u : ∀ a b, (a,b) ∈ ps → Ext ((a.read f).sub (only s)) (b.read f)) :
    Fixed ps r [i] := by
  refine ⟨fun x => long (f x),expand (only s),?_,fun x => long_ok (ok x),
    expand_ok (only_ok hs),?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact lo
  · intro a b e
    rw [long_read,long_read]
    exact (long_sub _ _).trans (u a b e)

theorem Retract.fixed (p : Retract r i j) (b : j.order ≤ r) (v : Fixed ps r [i]) :
    Fixed ps r [j] := by
  obtain ⟨f,s,d,u,fs,h⟩ := v
  have a := d _ List.mem_cons_self
  have q : KSub.Fits r p.read := only_ok (p.down.ok b)
  apply fixed_solution (f := fun x => (f x).sub p.read) b (fun x => (u x).sub q)
    (p.up.ok ((fs .top a).sub q))
  intro l m e
  rw [read_sub,read_sub]
  exact (p.simulate s _).trans ((ext_conv (h l m e)).sub p.read)

namespace Table
variable (T : Table r i j) (s : KSub [i] [i]) (f : Nat → Ty [i])

theorem half (a : Ty [i]) :
    Ext (((a.sub (T.read false false)).sub (only (T.first s))).sub (only (T.first s)))
      ((a.sub s).sub (T.read false false)) := by
  have v := T.left_step s a false false
  simp only [phase,Bool.false_eq_true,↓reduceIte,Con.sub_id] at v
  exact (v.sub _).trans (T.left_step s a true false)

def middle (n x : Nat) : Ty [j] :=
  if x = n+1 then (((lhs n).read f).sub (T.read false false)).sub (only (T.first s))
  else (f x).sub (T.read false false)

theorem half_wrap (u : (((lhs n).read f).sub s).Conv ((rhs n).read f)) :
    Ext (((lhs (n+1)).read (T.middle s f n)).sub (only (T.first s)))
      ((rhs (n+1)).read (T.middle s f n)) := by
  have h := reads (n := n) (f := T.middle s f n)
    (g := fun x => (f x).sub (T.read false false))
    (fun x p => ite_eq_right (by omega : x ≠ n+1))
  simp only [lhs,rhs,Form.read,h.1,h.2,read_sub]
  rw [middle,ite_eq_left rfl,Con.sub]
  exact .arr (.refl _) ((T.half s _).trans ((ext_conv u).sub _))

theorem fixed_double (T : Table r i j) (b : j.order ≤ r) (v : Fixed [(lhs n,rhs n)] r [i]) :
    Fixed [(lhs (n+1),rhs (n+1))] r [j] := by
  obtain ⟨f,s,d,o,u,h⟩ := v
  have a := T.first_ok (d _ List.mem_cons_self) b u
  have q := T.read_ok b false false
  apply fixed_solution (f := T.middle s f n) b _ a
  · intro l m e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact T.half_wrap _ _ (h _ _ List.mem_cons_self)
  · intro x
    rw [middle]
    split
    · exact ((Form.read.ok o _).sub q).sub (only_ok a)
    · exact (o _).sub q

end Table

end TLCA12.Offset.Pattern.Parameter.Arity
