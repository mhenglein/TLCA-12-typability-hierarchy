import TLCA12.ParameterTag

/-! A tag at consecutive kinds induces a tag at the next two kinds.
The third argument carries the query mode. Its payload remains available. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

namespace Tag
variable (T : Tag r i j)

def liftPack (l : j.order < r) (p : Retract r .star i) (b : Bool) :
    Op r (Tri i) (Tri j) where
  run f := lam3 (app2 (T.label.run x₃)
    (app3 (wk3 j f) (T.read.run x₁) (T.read.run x₂) (T.read.run x₃))
    (app2 (bit _ b) (p.down.run (T.read.run x₁)) (p.down.run (T.read.run x₂))))
  ok := by
    intro V f u
    have o := Nat.le_of_lt l
    exact lam3_ok l ⟨⟨T.label.ok o,⟨⟨⟨((u.ren _).ren _).ren _,T.read.ok o⟩,
      T.read.ok o⟩,T.read.ok o⟩⟩,⟨⟨bit_fits _ (by omega) b,p.down.ok (T.read.ok o)⟩,
      p.down.ok (T.read.ok o)⟩⟩
  sub _ _ := by
    simp only [lam3,lam2,app3,app2,x₁,x₂,x₃,wk3,wk2,Con.sub,Op.sub,bit_sub,
      Con.sub_wk,KSub.lift]
    rfl

def grab (a : i.order < r) (l m : Bool) : Op r (Tri j) (Tri i) where
  run f := lam3 (app3 (wk3 i f)
    ((T.pack l).run x₁) ((T.pack m).run x₂) ((T.pack false).run x₃))
  ok := by
    intro V f u
    have o := Nat.le_of_lt a
    exact lam3_ok a ⟨⟨⟨((u.ren _).ren _).ren _,(T.pack _).ok o⟩,
      (T.pack _).ok o⟩,(T.pack _).ok o⟩
  sub _ _ := by
    simp only [lam3,lam2,app3,app2,x₁,x₂,x₃,wk3,wk2,Con.sub,Op.sub,Con.sub_wk,KSub.lift]
    rfl

def liftLabel (l : i.order < r) (p : Retract r .star i) : Op r (Tri j) Flag where
  run f := lam2 (app3 (wk2 .star f)
    ((T.pack false).run (p.up.run fst)) ((T.pack false).run (p.up.run (.var .top)))
    ((T.pack true).run (blank _ i)))
  ok := by
    intro V f u
    have o : Kind.star.order ≤ r := Nat.zero_le _
    exact lam2_ok (show 0 < r by omega) ⟨⟨⟨(u.ren _).ren _,
      (T.pack _).ok (p.up.ok o)⟩,(T.pack _).ok (p.up.ok o)⟩,
      (T.pack _).ok (blank_fits _ (Nat.le_of_lt l))⟩
  sub _ _ := by
    simp only [lam2,app3,app2,fst,wk2,Con.sub,Op.sub,blank_sub,Con.sub_wk,KSub.lift]
    rfl

theorem query (l : j.order < r) (p : Retract r .star i)
    (x : Con V (Tri i)) (b z : Bool) (a c d : Con V i) :
    Ext (app3 ((T.liftPack l p b).run x)
      ((T.pack false).run a) ((T.pack false).run c) ((T.pack z).run d))
      (app2 (bit V z) (app3 x a c d) (app2 (bit V b) (p.down.run a) (p.down.run c))) := by
  apply Ext.trans (beta3 _ _ _ _)
  simp only [x₁,x₂,x₃,Op.sub,Con.sub,wk3_give,bit_sub,give3,give2]
  exact app2_ext (T.key _ _)
    (app3_ext (.refl _) (T.data _ _) (T.data _ _) (T.data _ _))
    (app2_ext (.refl _) (p.down.ext (T.data _ _)) (p.down.ext (T.data _ _)))

def step (a : i.order < r) (l : j.order < r) (p : Retract r .star i) :
    Tag r (Tri i) (Tri j) where
  pack := T.liftPack l p
  read := T.grab a false false
  label := T.liftLabel a p
  data x b := by
    apply ext3
    rw [wk3_op,wk3_op]
    apply Ext.trans (beta3 _ _ _ _)
    simp only [x₁,x₂,x₃,Op.sub,Con.sub,wk3_give,give3,give2]
    exact (T.query l p _ _ _ _ _ _).trans (choose_left _ _)
  key x b := by
    apply ext2
    rw [wk2_op,wk2_op]
    apply Ext.trans (beta2 _ _ _)
    simp only [app2,Op.sub,Con.sub,wk2_give,blank_sub,fst,give2]
    apply Ext.trans (T.query l p _ _ _ _ _ _)
    apply Ext.trans (choose_right _ _)
    simp only [wk2,bit_ren]
    exact app2_ext (.refl _) (p.law _) (p.law _)

end Tag

end TLCA12.Offset.Pattern.Parameter.Arity
