import TLCA12.ParameterLong

/-! A convenient derived congruence. It compares beta conversions of
expanded constructors and can test a function under a fresh variable. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

namespace Ext
variable {a b c : Con V i} {f g : Con V (.arr i j)}

theorem refl (a : Con V i) : Ext a a := Con.Conv.refl _

theorem symm (h : Ext a b) : Ext b a := Con.Conv.symm h

theorem trans (h : Ext a b) (p : Ext b c) : Ext a c := Con.Conv.trans h p

theorem ap (h : Ext f g) (p : Ext a b) : Ext (f.ap a) (g.ap b) := Con.Conv.ap h p

theorem arr {a b c d : Ty V} (u : Ext a b) (v : Ext c d) :
    Ext (.arr a c) (.arr b d) := Con.Conv.arr u v

theorem sub (h : Ext a b) (s : KSub V W) : Ext (a.sub s) (b.sub s) :=
  (long_sub a s).symm.trans ((Con.Conv.sub h _).trans (long_sub b s))

theorem subst (a : Con V i) {s t : KSub V W}
    (h : ∀ ⦃k⦄ (x : KVar V k), Ext (s x) (t x)) : Ext (a.sub s) (a.sub t) :=
  (long_sub a s).symm.trans ((Con.sub_congr _ h).trans (long_sub a t))

theorem ren (h : Ext a b) (u : KRen V W) : Ext (a.ren u) (b.ren u) := by
  rw [Con.ren_eq_sub,Con.ren_eq_sub]
  exact h.sub _

theorem abs (h : Ext ((f.ren KRen.wk).ap (.var .top))
    ((g.ren KRen.wk).ap (.var .top))) : Ext f g := by
  unfold Ext at h
  simp only [long,← long_ren] at h
  exact (long_fixed f).symm.trans ((Con.Conv.lam (eta_conv h)).trans (long_fixed g))

theorem lam {a b : Con (i :: V) j} (p : Ext a b) : Ext (.lam a) (.lam b) :=
  Con.Conv.lam p

theorem beta (a : Con (i :: V) j) (b : Con V i) :
    Ext ((Con.lam a).ap b) (a.openAt b) := ext_conv (.beta a b)

end Ext

def only (a : Con V i) : KSub [i] V
  | _, .top => a
  | _, .old x => nomatch x

theorem only_ok {a : Con V i} (h : a.Fits r) : KSub.Fits r (only a) := by
  intro j x _
  cases x with
  | top => exact h
  | old y => cases y

theorem only_sub (a : Con [i] j) (b : Con V i) (s : KSub V W) :
    (a.sub (only b)).sub s = a.sub (only (b.sub s)) := by
  rw [Con.sub_sub]
  apply congrArg (fun u => a.sub u)
  funext k x
  cases x with
  | top => rfl
  | old y => cases y

theorem only_ext (a : Con [i] j) {b c : Con V i} (h : Ext b c) :
    Ext (a.sub (only b)) (a.sub (only c)) := by
  apply Ext.subst
  intro k x
  cases x with
  | top => exact h
  | old y => cases y

theorem only_self (a : Con [i] j) : a.sub (only (.var .top)) = a := by
  have e : only (.var (.top (V := []) (k := i))) = KSub.identity := by
    funext k x
    cases x with
    | top => rfl
    | old y => cases y
  rw [e,Con.sub_id]

end TLCA12.Offset.Pattern.Parameter.Arity
