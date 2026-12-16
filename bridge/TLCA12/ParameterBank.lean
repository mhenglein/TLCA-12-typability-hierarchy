import TLCA12.ParameterBit

/-! A table with n binary arguments and 2^n entries of the same kind.
The leaf also applies its entry pointwise. This turns pointwise
agreement of all entries into beta conversion of whole tables. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W K : List Kind} {i j : Kind} {n : Nat}

def bank (j : Kind) : Nat → Kind
  | 0 => j
  | n+1 => .arr Flag (bank j n)

theorem bank_low (n : Nat) (h : j.order ≤ 1) : (bank j n).order ≤ 2 := by
  induction n with
  | zero => exact Nat.le_trans h (by decide)
  | succ n ih => exact Nat.max_le.mpr ⟨by decide,ih⟩

def bit (V : List Kind) : Bool → Con V Flag
  | false => left V
  | true => right V

theorem bit_sub (b : Bool) (u : KSub V W) : (bit V b).sub u = bit W b := by
  cases b <;> rfl

theorem bit_ok (b : Bool) : (bit V b).Fits 2 := by
  cases b
  · exact (leftFit V).mono (by decide)
  · exact (rightFit V).mono (by decide)

def get : (n : Nat) → Con V (bank j n) → Bits n → Con V j
  | 0, f, _ => f
  | n+1, f, (b,w) => get n (f.ap (bit V b)) w

theorem get_sub (f : Con V (bank j n)) (w : Bits n) (s : KSub V W) :
    (get n f w).sub s = get n (f.sub s) w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    rw [get,ih,get]
    exact congrArg (fun x => get n (j := j) ((f.sub s).ap x) w) (bit_sub b s)

theorem get_ok {f : Con V (bank j n)} (u : f.Fits 2) (w : Bits n) :
    (get n f w).Fits 2 := by
  induction n with
  | zero => exact u
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    exact ih (f := f.ap (bit V b)) ⟨u,bit_ok b⟩ w

theorem get_conv {f g : Con V (bank j n)} (u : f.Conv g) (w : Bits n) :
    (get n f w).Conv (get n g w) := by
  induction n with
  | zero => exact u
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    exact ih (f := f.ap (bit V b)) (g := g.ap (bit V b)) (.ap u (.refl _)) w

def branch (f : Bits (n+1) → Con V j) (w : Bits n) : Con (Flag :: V) j :=
  pointwise j (.var .top) ((f (false,w)).ren KRen.wk) ((f (true,w)).ren KRen.wk)

def build : (n : Nat) → {V : List Kind} → (Bits n → Con V j) → Con V (bank j n)
  | 0, V, f => pointwise j (left V) (f ()) (f ())
  | n+1, _, f => .lam (build n (branch f))

theorem build_ok (lo : j.order ≤ 1) {f : Bits n → Con V j}
    (ok : ∀ w, (f w).Fits 2) : (build n f).Fits 2 := by
  induction n generalizing V with
  | zero => exact point_ok ((leftFit V).mono (by decide)) (ok _) (ok _)
  | succ n ih =>
    exact ⟨bank_low (n+1) lo,ih (f := branch f)
      (fun _ => point_ok (show Flag.order ≤ 2 by decide) ((ok _).ren _) ((ok _).ren _))⟩

theorem build_sub (f : Bits n → Con V j) (s : KSub V W) :
    (build n f).sub s = build n (fun w => (f w).sub s) := by
  induction n generalizing V W with
  | zero => exact pairSub (left V) (f ()) (f ()) s
  | succ n ih =>
    simp only [build,Con.sub,ih,branch,pairSub,Con.sub_wk,KSub.lift]
    rfl

theorem build_conv {f g : Bits n → Con V j}
    (h : ∀ w, Test j (f w) (g w)) : (build n f).Conv (build n g) := by
  induction n generalizing V with
  | zero => exact point_conv _ (h ()) (h ())
  | succ n ih =>
    refine .lam (ih (f := branch f) (g := branch g) ?_)
    intro w
    exact fromConv (point_conv _ (testWeaken (h (false,w)) Flag)
      (testWeaken (h (true,w)) Flag))

theorem get_build (f : Bits n → Con V j) (w : Bits n) :
    Test j (get n (build n f) w) (f w) := by
  induction n with
  | zero => cases w; exact (laws _ _).1
  | succ n ih =>
    obtain ⟨b,w⟩ := w
    rw [get,build]
    refine chain (fromConv (get_conv (.beta (build n (branch f)) (bit V b)) w)) ?_
    rw [Con.openAt,build_sub]
    refine chain (ih _ w) ?_
    simp only [branch,pairSub,Con.sub,KSub.first,cancel]
    cases b
    · exact (laws _ _).1
    · exact (laws _ _).2

end TLCA12.Offset.Pattern.Parameter
