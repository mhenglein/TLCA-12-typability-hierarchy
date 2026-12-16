import TLCA12.ParameterTagStep

/-! Four independent cells in one parameter of the next order.
All arities stay bounded by three, including the arities inside
the kind of the parameter. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

theorem tags (h : n+2 ≤ r) : Nonempty (Tag r (U (n+1)) (U (n+2))) := by
  induction n with
  | zero =>
    obtain ⟨p⟩ := universal_one .atom (Nat.zero_le _) (show 1 ≤ r by omega)
    exact ⟨Tag.initial h p⟩
  | succ n ih =>
    obtain ⟨p⟩ := universal .atom (Nat.zero_le (n+1)) (show n+1 ≤ r by omega)
    obtain ⟨T⟩ := ih (by omega)
    have a : (U (n+1)).order < r := by rw [U_order]; omega
    have b : (U (n+2)).order < r := by rw [U_order]; omega
    exact ⟨T.step a b p⟩

abbrev Four (α : Type) := Bool → Bool → α

def choose (a b : Con V Flag) (f : Four (Ty V)) :=
  app2 a (app2 b (f false false) (f false true)) (app2 b (f true false) (f true true))

theorem choose_ok {a b : Con V Flag} {f : Four (Ty V)}
    (p : a.Fits r) (q : b.Fits r) (h : ∀ l m, (f l m).Fits r) : (choose a b f).Fits r :=
  ⟨⟨p,⟨⟨q,h _ _⟩,h _ _⟩⟩,⟨⟨q,h _ _⟩,h _ _⟩⟩

theorem choose_ext {a b c d : Con V Flag} {f g : Four (Ty V)}
    (p : Ext a c) (q : Ext b d) (h : ∀ l m, Ext (f l m) (g l m)) :
    Ext (choose a b f) (choose c d g) :=
  app2_ext p (app2_ext q (h _ _) (h _ _)) (app2_ext q (h _ _) (h _ _))

theorem choose_value (f : Four (Ty V)) (l m : Bool) :
    Ext (choose (bit V l) (bit V m) f) (f l m) := by
  cases l <;> cases m
  · exact (choose_left _ _).trans (choose_left _ _)
  · exact (choose_left _ _).trans (choose_right _ _)
  · exact (choose_right _ _).trans (choose_left _ _)
  · exact (choose_right _ _).trans (choose_right _ _)

namespace Tag
variable (T : Tag r i j)

def store (f : Four (Con V (Tri i))) : Con V (Tri j) :=
  lam3 (choose (T.label.run x₁) (T.label.run x₂) (fun l m =>
    app3 (wk3 j (f l m)) (T.read.run x₁) (T.read.run x₂) (T.read.run x₃)))

theorem store_ok (a : j.order < r) {f : Four (Con V (Tri i))}
    (h : ∀ l m, (f l m).Fits r) : (T.store f).Fits r := by
  have o := Nat.le_of_lt a
  apply lam3_ok a
  exact choose_ok (T.label.ok o) (T.label.ok o) (fun l m =>
    ⟨⟨⟨(((h l m).ren _).ren _).ren _,T.read.ok o⟩,T.read.ok o⟩,T.read.ok o⟩)

theorem store_sub (f : Four (Con V (Tri i))) (s : KSub V W) :
    (T.store f).sub s = T.store (fun l m => (f l m).sub s) := by
  simp only [store,lam3,lam2,choose,app3,app2,x₁,x₂,x₃,wk3,wk2,Con.sub,Op.sub,
    Con.sub_wk,KSub.lift]
  rfl

theorem store_ext {f g : Four (Con V (Tri i))}
    (h : ∀ l m, Ext (f l m) (g l m)) : Ext (T.store f) (T.store g) := by
  apply Ext.lam
  apply Ext.lam
  apply Ext.lam
  apply choose_ext (.refl _) (.refl _)
  intro l m
  exact app3_ext ((((h l m).ren _).ren _).ren _) (.refl _) (.refl _) (.refl _)

end Tag

end TLCA12.Offset.Pattern.Parameter.Arity
