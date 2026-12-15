import TLCA12.ParameterBank

/-! Put a heterogeneous first-order context in one table. A short
constructor ignores leading dummy arguments. Read it back by supplying
closed types for precisely those extra arguments. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W K : List Kind} {i j : Kind} {n : Nat}

def ar (n : Nat) := Target.arity n

def args : Kind → Nat
  | .star => 0
  | .arr _ j => args j + 1

def maxArgs : List Kind → Nat
  | [] => 0
  | k :: K => max (args k) (maxArgs K)

theorem maxArgs_le (x : KVar K j) : args j ≤ maxArgs K := by
  induction x with
  | top => exact Nat.le_max_left _ _
  | old x ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem shape (h : j.order ≤ 1) : j = ar (args j) := by
  induction j with
  | star => rfl
  | arr i j _ ih =>
    have z : i = .star := by
      cases i with
      | star => rfl
      | arr => simp only [Kind.order] at h; omega
    subst i
    exact congrArg (Kind.arr .star) (ih (Nat.max_le.mp h).2)

structure Pad (i j : Kind) where
  up : {V : List Kind} → Con V i → Con V j
  down : {V : List Kind} → Con V j → Con V i
  up_ok : ∀ {V} {a : Con V i}, a.Fits 2 → (up a).Fits 2
  down_ok : ∀ {V} {a : Con V j}, a.Fits 2 → (down a).Fits 2
  up_sub : ∀ {V W} (a : Con V i) (s : KSub V W), (up a).sub s = up (a.sub s)
  down_sub : ∀ {V W} (a : Con V j) (s : KSub V W), (down a).sub s = down (a.sub s)
  down_conv : ∀ {V} {a b : Con V j}, a.Conv b → (down a).Conv (down b)
  up_test : ∀ {V} {a b : Con V i}, Test i a b → Test j (up a) (up b)
  down_test : ∀ {V} {a b : Con V j}, Test j a b → Test i (down a) (down b)
  cancel : ∀ {V} (a : Con V i), (down (up a)).Conv a

def Pad.same (j : Kind) : Pad j j where
  up a := a
  down a := a
  up_ok h := h
  down_ok h := h
  up_sub _ _ := rfl
  down_sub _ _ := rfl
  down_conv h := h
  up_test h := h
  down_test h := h
  cancel a := .refl a

def Pad.more (p : Pad i j) (lo : j.order ≤ 1) : Pad i (.arr .star j) where
  up a := .lam ((p.up a).ren KRen.wk)
  down a := p.down (a.ap (blank _ .star))
  up_ok h := ⟨Nat.max_le.mpr ⟨by decide,Nat.le_trans lo (by decide)⟩,(p.up_ok h).ren _⟩
  down_ok h := p.down_ok ⟨h,Nat.zero_le _,Nat.zero_le _⟩
  up_sub a s := by rw [Con.sub,Con.sub_wk,p.up_sub]
  down_sub a s := p.down_sub _ s
  down_conv h := p.down_conv (.ap h (.refl _))
  up_test h := abstractTest (testWeaken (p.up_test h) _)
  down_test h := p.down_test (testApply (i := .star) (j := j) h _)
  cancel a := by
    have u := Con.Conv.beta ((p.up a).ren (KRen.wk (j := .star))) (blank _ .star)
    rw [Con.open_wk] at u
    exact (p.down_conv u).trans (p.cancel a)

theorem Pad.exists (lo : i.order ≤ 1) (h : args i ≤ n) : Nonempty (Pad i (ar n)) := by
  induction h with
  | refl =>
    have e := shape lo
    exact ⟨e ▸ Pad.same i⟩
  | step h ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.more (Target.arity_le _)⟩

end TLCA12.Offset.Pattern.Parameter
