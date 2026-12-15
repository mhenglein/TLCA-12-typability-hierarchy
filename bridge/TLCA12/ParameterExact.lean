import TLCA12.ParameterAttain

/-! Exact unshared sizes with the right reading fixed. A single
ground solution attains all the minima. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {n r : Nat} {f : Nat → Ty K}

def Request (n r : Nat) (f : Nat → Ty K) (s : KSub K K) :=
  Bounded r K ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧
    Ranked r [((lhs n).read f).sub s] (.var 0) ((rhs n).read f)

theorem actual (hn : 0 < n) (u : Request n r f s) :
    (((lhs n).read f).sub s).Conv ((rhs n).read f) := by
  have v := from_use (f := f) (s := s) (t := KSub.identity) (r := r) hn
    (by rw [Con.sub_id];exact u.2.2.2)
  rwa [Pairs.Holds,Con.sub_id] at v

theorem lower (hn : 0 < n) (hr : r ≤ 2) (u : Request n r f s) :
    2 * 2^n ≤ fillSize n f + n + 1 ∧
    2 * 2^n ≤ size ((lhs n).read f) + 1 ∧
    2 * 2^n + 1 ≤ size (((lhs n).read f).sub s) ∧
    2 * 2^n + 1 ≤ size ((rhs n).read f) := by
  have v := actual hn u
  obtain ⟨_,o,b,_⟩ := u
  have a := left_cost v (.refl _) ((Form.read.ok o _).mono hr)
  exact ⟨by rw [← left_size]; exact a,a,right_cost v v (((Form.read.ok o _).sub b).mono hr),
    right_cost v (.refl _) ((Form.read.ok o _).mono hr)⟩

theorem sharp (n r : Nat) :
    ∃ (K : List Kind) (f : Nat → Ty K) (s : KSub K K),
      Request n r f s ∧ K.length = 2^n ∧
      2 * 2^n = fillSize n f + n + 1 ∧
      2 * 2^n = size ((lhs n).read f) + 1 ∧
      2 * 2^n + 1 = size (((lhs n).read f).sub s) ∧
      2 * 2^n + 1 = size ((rhs n).read f) := by
  have hd := Nat.pow_pos (by decide : 0 < 2) (n := n)
  obtain ⟨K,s,A,l,b,u,o,e,c⟩ := stride hd r
  obtain ⟨f,y,z,v,w⟩ := short_wrap (n := n) (d := 1) u o
    (by rw [Nat.one_mul];exact e) (by rw [Nat.one_mul];exact c)
  have p : ((lhs n).read f).sub s = (rhs n).read f := v
  have a : size ((lhs n).read f) + 1 = 2 * 2^n := w 0 (by decide)
  have i : size A = 1 := c 0 hd
  have g := right_size n f
  rw [z,i] at g
  refine ⟨K,f,s,⟨b,y,u,?_⟩,l,?_,a.symm,?_,?_⟩
  · rw [p]
    exact .var rfl (Form.read.ok y _)
  · rw [← left_size,a]
  · rw [p,g,a]
  · rw [g,a]

end TLCA12.Offset.Pattern.Parameter.Raw
