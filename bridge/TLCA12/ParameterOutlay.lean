import TLCA12.ParameterHeader

/-! Both substitution columns are written, including identity.
A fixed-side solution must have a non-variable moving image. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}

def images (s : KSub K V) (xs : List (Slot K)) :=
  (xs.map (fun x => size (s x.2) + 1)).sum

theorem column (s : KSub K V) (xs : List (Slot K)) :
    2*xs.length ≤ images s xs ∧
      ∀ x ∈ xs, 3 ≤ size (s x.2) → 2*xs.length + 2 ≤ images s xs := by
  induction xs with
  | nil =>
    refine ⟨Nat.le_refl _,?_⟩
    intro x hx
    cases hx
  | cons x xs ih =>
    have h : images s (x :: xs) = size (s x.2) + 1 + images s xs := rfl
    have := leaves_pos (s x.2)
    have := leaves_cost (s x.2)
    rw [h,List.length_cons]
    constructor
    · omega
    · intro y a b
      rcases List.mem_cons.mp a with rfl|e
      · omega
      · have := ih.2 y e b
        omega

theorem image_floor (v : (((lhs n).read f).sub s).Conv ((rhs n).read f)) :
    2*K.length + 2 ≤ images s (slots K) := by
  obtain ⟨x,z⟩ := active v
  have a := (column s (slots K)).2 x (slots_all x) z
  rwa [slots_length] at a

theorem data (n : Nat) (f : Nat → Ty K) (s : KSub K K) :
    dataSize n f s KSub.identity = header K + images s (slots K) + fillSize n f := rfl

theorem final_line {A B : Ty K} (u : Written r [A] (.var 0) B p) :
    header K + size A + size B + 2 ≤ p := by
  unfold header
  cases u <;> simp only [line,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tm.nodes] <;>
    omega

theorem ground_header (h : header K = K.length) : Bounded 0 K := by
  intro j a
  have := header_at j a
  omega

end TLCA12.Offset.Pattern.Parameter.Charge
