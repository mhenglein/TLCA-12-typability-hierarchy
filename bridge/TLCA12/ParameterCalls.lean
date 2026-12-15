import TLCA12.ParameterTriple

/-! Pointwise tests and binary selectors used to store a tag. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

theorem ext2 {a b : Con V (Pair i)}
    (h : Ext (app2 (wk2 i a) fst (.var .top)) (app2 (wk2 i b) fst (.var .top))) :
    Ext a b := .abs (.abs h)

theorem ext3 {a b : Con V (Tri i)}
    (h : Ext (app3 (wk3 i a) x₁ x₂ x₃) (app3 (wk3 i b) x₁ x₂ x₃)) :
    Ext a b := .abs (.abs (.abs h))

theorem app2_ext {f g : Con V (Pair i)} {a b c d : Con V i}
    (p : Ext f g) (s : Ext a c) (t : Ext b d) :
    Ext (app2 f a b) (app2 g c d) := .ap (.ap p s) t

theorem app3_ext {f g : Con V (Tri i)} {a b c d e u : Con V i}
    (p : Ext f g) (s : Ext a d) (t : Ext b e) (v : Ext c u) :
    Ext (app3 f a b c) (app3 g d e u) := app2_ext (.ap p s) t v

theorem lam2_ok {t : Ty (i :: i :: V)} (h : i.order < r) (p : t.Fits r) :
    (lam2 t).Fits r := by
  have e : (Kind.arr i .star).order ≤ r := Nat.max_le.mpr ⟨h,Nat.zero_le _⟩
  exact ⟨Nat.max_le.mpr ⟨h,e⟩,e,p⟩

theorem lam3_ok {t : Ty (i :: i :: i :: V)} (h : i.order < r) (p : t.Fits r) :
    (lam3 t).Fits r := ⟨Nat.max_le.mpr ⟨h,(lam2_ok h p).order⟩,lam2_ok h p⟩

theorem choose_left (u v : Ty V) : Ext (app2 (bit V false) u v) u :=
  ext_conv (Selector.fstC u v)

theorem choose_right (u v : Ty V) : Ext (app2 (bit V true) u v) v :=
  ext_conv (Selector.sndC u v)

theorem bit_fits (V : List Kind) (h : 1 ≤ r) (b : Bool) : (bit V b).Fits r := by
  cases b
  · exact (leftFit _).mono h
  · exact (rightFit _).mono h

theorem bit_ren (b : Bool) (f : KRen V W) : (bit V b).ren f = bit W b := by
  cases b <;> rfl

theorem wk2_op (a : Op r i j) (x : Con V i) :
    wk2 k (a.run x) = a.run (wk2 k x) := by
  unfold wk2
  rw [a.ren,a.ren]

theorem wk3_op (a : Op r i j) (x : Con V i) :
    wk3 k (a.run x) = a.run (wk3 k x) := by
  unfold wk3
  rw [wk2_op,a.ren]

end TLCA12.Offset.Pattern.Parameter.Arity
