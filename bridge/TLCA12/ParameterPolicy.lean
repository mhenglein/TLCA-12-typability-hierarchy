import TLCA12.ParameterRate

/-! One list of necessary allowances works for every downward-closed
rule on the fillings. The converse costs a common polynomial factor. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

abbrev Policy := (Nat → Nat) → Prop

def Down (n : Nat) (P : Policy) :=
  ∀ ⦃x y : Nat → Nat⦄, (∀ i ≤ n, x i ≤ y i) → P y → P x

def Feasible (n : Nat) (P : Policy) (m : Nat) :=
  ∃ (K : List Kind) (f : Nat → Ty K) (s : KSub K K) (p : Nat),
    Charge.Bill n 3 f s p ∧ P (fun i => uses (f i)) ∧ Charge.total n f s p ≤ m

variable {P : Policy}

theorem member (i : Nat) (l : i ≤ n) : size (f i) ≤ fillSize n f := by
  have sub (xs : List Nat) (u : i ∈ xs) :
      size (f i) ≤ (xs.map (fun j => size (f j))).sum := by
    induction xs with
    | nil => cases u
    | cons j xs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp u with rfl|w
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih w) (Nat.le_add_left _ _)
  exact sub _ (List.mem_range.mpr (by omega))

theorem least (v : (((lhs n).read f).sub s).Conv ((rhs n).read f)) (ok : ∀ i, (f i).Fits 3)
    (hb : 0 < b) (e : fillSize n f ≤ 2^b) (i : Nat) (l : i ≤ n) : need b i ≤ uses (f i) := by
  cases i with
  | zero => simp [need]
  | succ i =>
    have w := hole v i l (ok _) (Nat.le_refl _)
    have a := Nat.le_trans w (Nat.pow_le_pow_left (Nat.le_trans (member _ l) e) _)
    rw [← Nat.pow_mul,Nat.mul_comm b] at a
    exact needed hb (i+1) (by have := exponents a;omega)

theorem required (hn : 0 < n) (hb : 0 < b) (d : Down n P) (v : Feasible n P (2^b)) :
    P (need b) := by
  obtain ⟨V,g,t,a,q,y,e⟩ := v
  rw [Charge.total,Charge.data] at e
  exact d (least (actual hn q.use) q.2.1 hb (by omega)) y

theorem attainable (hb : 0 < b) (d : Down n P) (v : P (need b)) :
    Feasible n P (budget n b) := by
  obtain ⟨g,a,w,u,l⟩ := witness (n := n) (b := b) (.inl hb)
  exact ⟨ctx n,g,Linear.shift n,a,w,d (fun i _ => u i) v,l⟩

theorem criterion (hn : 0 < n) (hb : 0 < b) (d : Down n P) :
    (Feasible n P (2^b) → P (need b)) ∧ (P (need b) → Feasible n P (budget n b)) :=
  ⟨required hn hb d,attainable hb d⟩

theorem Feasible.raise (v : Feasible n P p) (l : p ≤ q) : Feasible n P q := by
  obtain ⟨V,g,t,a,u,e,w⟩ := v
  exact ⟨V,g,t,a,u,e,Nat.le_trans w l⟩

end TLCA12.Offset.Pattern.Parameter.Reuse
