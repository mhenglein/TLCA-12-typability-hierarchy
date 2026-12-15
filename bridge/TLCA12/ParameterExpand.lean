import TLCA12.ParameterSmall
import TLCA12.ParameterDetermine

/-! At order two use the same counter. Expanding the local
abbreviations removes its need for order-three binders. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

open Spine

theorem normal_tree {f : Con V (Reg n)} (h : f.Fits 2) :
    (nf (tree n f)).Fits 2 := by
  induction n with
  | zero => exact nf_fits h
  | succ n ih =>
    rw [nf_eq (tree_split f),nf_arr]
    exact ⟨ih (part_ok h (Nat.le_refl _) false),ih (part_ok h (Nat.le_refl _) true)⟩

theorem normal_fill {f : Con V (Reg n)} (h : f.Fits 2) (i : Nat) :
    (nf (fill n f i)).Fits 2 := by
  induction n with
  | zero => exact nf_fits h
  | succ n ih =>
    rw [fill]
    split
    · exact normal_tree (part_ok h (Nat.le_refl _) true)
    · exact ih (part_ok h (Nat.le_refl _) false)

theorem normal_read {X : Type} (f : X → Ty V) (a : Form X) :
    a.read (fun i => nf (f i)) = nf (a.read f) := by
  induction a with
  | hole => rfl
  | arr a b u v => rw [Form.read,Form.read,nf_arr,u,v]

theorem expanded (n : Nat) :
    Pairs.Holds (fun i => nf (code n i)) (tick n) KSub.identity (lhs n) (rhs n) := by
  rw [Pairs.Holds,normal_read,normal_read]
  exact ((conv_nf _).symm.sub _).trans ((Con.Conv.trans (correct n)) ((conv_nf _).sub _))

theorem binary_counter (n : Nat) : Equations [(lhs n,rhs n)] 2 (ctx n) := by
  refine ⟨fun i => nf (code n i),tick n,KSub.identity,?_,
    normal_fill (reg_ok _),tick_ok _,fun ⦃_⦄ _ h => h,?_,?_⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact bank_low _ (Nat.zero_le _)
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · intro a b e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact expanded n

end TLCA12.Offset.Pattern.Parameter.Compact
