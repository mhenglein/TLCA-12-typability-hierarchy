import TLCA12.ParameterCalls

/-! Store a bit and a payload. At the first step an extra selector
chooses between querying the payload and querying the tag. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

structure Tag (r : Nat) (i j : Kind) where
  pack : Bool → Op r i j
  read : Op r j i
  label : Op r j Flag
  data : ∀ {V} (x : Con V i) (b : Bool), Ext (read.run ((pack b).run x)) x
  key : ∀ {V} (x : Con V i) (b : Bool), Ext (label.run ((pack b).run x)) (bit V b)

namespace Tag

def initialPack (h : 2 ≤ r) (p : Retract r .star Flag) (b : Bool) :
    Op r Flag (Tri Flag) where
  run f := lam3 (app2 x₃
    (app2 (wk3 Flag f) (p.down.run x₁) (p.down.run x₂))
    (app2 (bit _ b) (p.down.run x₁) (p.down.run x₂)))
  ok := by
    intro V f u
    have e : Flag.order < r := h
    have o := Nat.le_of_lt e
    exact lam3_ok e ⟨⟨o,⟨⟨((u.ren _).ren _).ren _,p.down.ok o⟩,p.down.ok o⟩⟩,
      ⟨⟨bit_fits _ o b,p.down.ok o⟩,p.down.ok o⟩⟩
  sub _ _ := by
    simp only [lam3,lam2,app2,x₁,x₂,x₃,wk3,wk2,Con.sub,p.down.sub,
      bit_sub,Con.sub_wk,KSub.lift]
    rfl

def initialAsk (h : 2 ≤ r) (p : Retract r .star Flag) (b : Bool) :
    Op r (Tri Flag) Flag where
  run f := lam2 (app3 (wk2 .star f) (p.up.run fst) (p.up.run (.var .top)) (bit _ b))
  ok := by
    intro V f u
    have o : Kind.star.order ≤ r := Nat.zero_le _
    exact lam2_ok (show 0 < r by omega)
      ⟨⟨⟨(u.ren _).ren _,p.up.ok o⟩,p.up.ok o⟩,bit_fits _ (by omega) b⟩
  sub _ _ := by
    simp only [lam2,app3,app2,fst,wk2,Con.sub,p.up.sub,bit_sub,Con.sub_wk,KSub.lift]
    rfl

theorem initial_value (h : 2 ≤ r) (p : Retract r .star Flag)
    (x : Con V Flag) (b z : Bool) (a c : Ty V) :
    Ext (app2 ((initialAsk h p z).run ((initialPack h p b).run x)) a c)
      (app2 (bit V z) (app2 x a c) (app2 (bit V b) a c)) := by
  apply Ext.trans (beta2 _ _ _)
  simp only [app2,Op.sub,Con.sub,wk2_give,bit_sub,fst,give2]
  apply Ext.trans (beta3 _ _ _ _)
  simp only [x₁,x₂,Op.sub,Con.sub,wk3_give,bit_sub,give3,give2]
  exact app2_ext (.refl _) (app2_ext (.refl _) (p.law _) (p.law _))
    (app2_ext (.refl _) (p.law _) (p.law _))

def initial (h : 2 ≤ r) (p : Retract r .star Flag) : Tag r Flag (Tri Flag) where
  pack := initialPack h p
  read := initialAsk h p false
  label := initialAsk h p true
  data x b := by
    apply ext2
    rw [wk2_op,wk2_op]
    exact (initial_value h p _ _ _ _ _).trans (choose_left _ _)
  key x b := by
    apply ext2
    rw [wk2_op,wk2_op]
    have u := initial_value h p (wk2 .star x) b true fst (.var .top)
    simp only [wk2,bit_ren]
    exact u.trans (choose_right _ _)

end Tag

end TLCA12.Offset.Pattern.Parameter.Arity
