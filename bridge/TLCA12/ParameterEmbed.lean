import TLCA12.ParameterRetract

/-! Enlarge the one free parameter along a retraction. Each action
is encoded independently, with commutation on the whole new context. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

theorem blank_fits (V : List Kind) (h : i.order ≤ r) : (blank V i).Fits r := by
  induction i generalizing V with
  | star => exact botFits
  | arr a b _ p => exact ⟨h,p _ (Nat.max_le.mp h).2⟩

namespace Retract

def pad (h : (Kind.arr i j).order ≤ r) : Retract r j (.arr i j) where
  up := {
    run := fun a => .lam (a.ren KRen.wk)
    ok := fun u => ⟨h,u.ren _⟩
    sub := fun a s => congrArg Con.lam (Con.sub_wk a s i) }
  down := {
    run := fun a => a.ap (blank _ i)
    ok := fun u => ⟨u,blank_fits _ (Nat.le_of_succ_le (Nat.max_le.mp h).1)⟩
    sub := fun a s => congrArg (a.sub s).ap (blank_sub i s) }
  law a := by
    apply Ext.trans (Ext.beta _ _)
    rw [Con.open_wk]
    exact .refl _

variable (p : Retract r i j)

def read : KSub [i] [j] := only (p.down.run (.var .top))

def send (s : KSub [i] [i]) : Con [j] j := p.up.run ((s .top).sub p.read)

theorem simulate (s : KSub [i] [i]) (a : Con [i] k) :
    Ext ((a.sub p.read).sub (only (p.send s))) ((a.sub s).sub p.read) := by
  rw [Con.sub_sub,Con.sub_sub]
  apply Ext.subst
  intro l x
  cases x with
  | top =>
    change Ext ((p.down.run (.var .top)).sub (only (p.send s))) _
    rw [p.down.sub]
    exact p.law _
  | old y => cases y

theorem preserve {s t : KSub [i] [i]} (h : Commute s t) :
    Ext ((p.send s).sub (only (p.send t))) ((p.send t).sub (only (p.send s))) := by
  unfold send
  rw [p.up.sub,p.up.sub]
  exact p.up.ext ((p.simulate _ _).trans
    (((ext_conv (action_equal h)).sub p.read).trans (p.simulate _ _).symm))

theorem transport {X : Type} {ps : Pairs X} (p : Retract r i j)
    (hi : j.order ≤ r) (v : Equations ps r [i]) : Equations ps r [j] := by
  obtain ⟨f,s,t,d,u,fs,ft,c,h⟩ := v
  have a := d _ List.mem_cons_self
  have q : KSub.Fits r p.read := only_ok (p.down.ok hi)
  apply singleton_solution (f := fun x => (f x).sub p.read) hi (fun x => (u x).sub q)
    (p.up.ok ((fs .top a).sub q)) (p.up.ok ((ft .top a).sub q)) (p.preserve c)
  intro l m e
  rw [read_sub,read_sub]
  exact (p.simulate s _).trans (((ext_conv (h l m e)).sub p.read).trans (p.simulate t _).symm)

end Retract

end TLCA12.Offset.Pattern.Parameter.Arity
