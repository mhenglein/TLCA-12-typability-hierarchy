import TLCA12.ParameterPad
import TLCA12.LiftSiteTrim

/-! Store or retrieve a whole family of constructors. At unused binary
addresses write a closed default. No uniqueness of inhabitants is needed. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W K : List Kind} {i j : Kind} {n : Nat}

theorem blank_sub (j : Kind) (s : KSub V W) : (blank V j).sub s = blank W j := by
  induction j generalizing V W with
  | star => rfl
  | arr i j _ ih => exact congrArg Con.lam (ih (s.lift i))

theorem blank_ok (V : List Kind) (h : j.order ≤ 2) : (blank V j).Fits 2 := by
  induction j generalizing V with
  | star => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | arr i j _ ih => exact ⟨h,ih _ (Nat.max_le.mp h).2⟩

structure Layout (K : List Kind) (n : Nat) : Prop where
  low : Bounded 1 K
  room : K.length ≤ 2^n

abbrev header (K : List Kind) (n : Nat) := bank (ar (maxArgs K)) n

theorem header_low (K : List Kind) (n : Nat) : (header K n).order ≤ 2 :=
  bank_low _ (Target.arity_le _)

namespace Layout
variable (D : Layout K n)

noncomputable def pad (x : Slot K) : Pad x.1 (ar (maxArgs K)) :=
  Classical.choice (Pad.exists (LiftSite.bound D.low x.2) (maxArgs_le x.2))

noncomputable def read (x : KVar K i) (f : Con V (header K n)) : Con V i :=
  (D.pad ⟨i,x⟩).down (get n f (address n ⟨i,x⟩))

open Classical in
noncomputable def cells (s : KSub K V) (w : Bits n) : Con V (ar (maxArgs K)) :=
  if h : ∃ x : Slot K, address n x = w then
    (D.pad h.choose).up (s h.choose.2)
  else blank V _

noncomputable def write (s : KSub K V) : Con V (header K n) := build n (D.cells s)

theorem at_address (s : KSub K V) (x : Slot K) :
    D.cells s (address n x) = (D.pad x).up (s x.2) := by
  unfold cells
  split
  · rename_i h
    rw [address_inj D.room h.choose_spec]
  · rename_i h
    exact (h ⟨x,rfl⟩).elim

theorem read_ok (x : KVar K i) {f : Con V (header K n)} (h : f.Fits 2) :
    (D.read x f).Fits 2 := (D.pad _).down_ok (get_ok h _)

theorem write_ok {s : KSub K V} (h : ∀ ⦃i⦄ (x : KVar K i), (s x).Fits 2) :
    (D.write s).Fits 2 := by
  apply build_ok (Target.arity_le _)
  intro w
  rw [cells]
  split
  · exact (D.pad _).up_ok (h _)
  · exact blank_ok _ (Nat.le_trans (Target.arity_le _) (by decide))

theorem read_sub (x : KVar K i) (f : Con V (header K n)) (s : KSub V W) :
    (D.read x f).sub s = D.read x (f.sub s) := by
  rw [read,Pad.down_sub,get_sub,read]

theorem write_sub (s : KSub K V) (u : KSub V W) :
    (D.write s).sub u = D.write (fun ⦃_⦄ x => (s x).sub u) := by
  rw [write,build_sub,write]
  apply congrArg (build n)
  funext w
  unfold cells
  split
  · exact Pad.up_sub _ _ _
  · exact blank_sub _ _

theorem project (x : KVar K i) (s : KSub K V) :
    Test i (D.read x (D.write s)) (s x) := by
  have u := get_build (D.cells s) (address n ⟨i,x⟩)
  rw [D.at_address] at u
  exact chain ((D.pad ⟨i,x⟩).down_test u) (fromConv ((D.pad ⟨i,x⟩).cancel _))

theorem compare {s t : KSub K V} (h : ∀ ⦃i⦄ (x : KVar K i), Test i (s x) (t x)) :
    (D.write s).Conv (D.write t) := by
  apply build_conv
  intro w
  unfold cells
  split
  · exact (D.pad _).up_test (h _)
  · exact fromConv (.refl _)

end Layout

end TLCA12.Offset.Pattern.Parameter
