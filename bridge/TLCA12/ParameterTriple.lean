import TLCA12.ParameterUniversal

/-! Binding two or three arguments at once. These are abbreviations
for ordinary constructor terms in the source calculus. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

abbrev Pair (i : Kind) := Kind.arr i (.arr i .star)

abbrev wk2 (i : Kind) (a : Con V j) : Con (i :: i :: V) j :=
  (a.ren KRen.wk).ren KRen.wk

abbrev wk3 (i : Kind) (a : Con V j) : Con (i :: i :: i :: V) j :=
  (wk2 i a).ren KRen.wk

abbrev fst : Con (i :: i :: V) i := .var (.old .top)
abbrev x₁ : Con (i :: i :: i :: V) i := .var (.old (.old .top))
abbrev x₂ : Con (i :: i :: i :: V) i := .var (.old .top)
abbrev x₃ : Con (i :: i :: i :: V) i := .var .top

abbrev app2 (f : Con V (Pair i)) (a b : Con V i) := (f.ap a).ap b
abbrev app3 (f : Con V (Tri i)) (a b c : Con V i) := app2 (f.ap a) b c
abbrev lam2 (a : Ty (i :: i :: V)) : Con V (Pair i) := .lam (.lam a)
abbrev lam3 (a : Ty (i :: i :: i :: V)) : Con V (Tri i) := .lam (lam2 a)

def give2 (x y : Con V i) : KSub (i :: i :: V) V
  | _, .top => y
  | _, .old .top => x
  | _, .old (.old z) => .var z

def give3 (x y z : Con V i) : KSub (i :: i :: i :: V) V
  | _, .top => z
  | _, .old a => give2 x y a

theorem wk2_give (f : Con V j) (a b : Con V i) :
    (wk2 i f).sub (give2 a b) = f := by
  unfold wk2
  rw [Con.ren_sub,Con.ren_sub]
  exact Con.sub_id f

theorem wk3_give (f : Con V j) (a b c : Con V i) :
    (wk3 i f).sub (give3 a b c) = f := by
  unfold wk3
  rw [Con.ren_sub]
  exact wk2_give f _ _

theorem beta2 (f : Ty (i :: i :: V)) (a b : Con V i) :
    Ext (app2 (lam2 f) a b) (f.sub (give2 a b)) := by
  apply Ext.trans (Ext.ap (Ext.beta _ _) (.refl _))
  apply Ext.trans (Ext.beta _ _)
  unfold Con.openAt
  rw [Con.sub_sub]
  have e : (fun ⦃k⦄ (x : KVar (i :: i :: V) k) =>
      (((KSub.first a).lift i) x).sub (KSub.first b)) = give2 a b := by
    funext k x
    cases x with
    | top => rfl
    | old y =>
      cases y with
      | top => exact Con.open_wk a b
      | old => rfl
  rw [e]
  exact .refl _

theorem beta3 (f : Ty (i :: i :: i :: V)) (a b c : Con V i) :
    Ext (app3 (lam3 f) a b c) (f.sub (give3 a b c)) := by
  apply Ext.trans (Ext.ap (Ext.ap (Ext.beta _ _) (.refl _)) (.refl _))
  apply Ext.trans (beta2 _ _ _)
  rw [Con.sub_sub]
  have e : (fun ⦃k⦄ (x : KVar (i :: i :: i :: V) k) =>
      ((((KSub.first a).lift i).lift i) x).sub (give2 b c)) = give3 a b c := by
    funext k x
    cases x with
    | top => rfl
    | old y =>
      cases y with
      | top => rfl
      | old z =>
        cases z with
        | top => exact wk2_give a b c
        | old => rfl
  rw [e]
  exact .refl _

end TLCA12.Offset.Pattern.Parameter.Arity
