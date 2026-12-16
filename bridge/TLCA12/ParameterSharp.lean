import TLCA12.ParameterCycle
import TLCA12.ParameterPack
import TLCA12.PatternCriterion

/-! A single order-two parameter suffices for every solvable finite
system. In the sharp family it takes only n binary arguments. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {ps : Pairs X} {r : Nat}

theorem read_sub (a : Form X) (f : X → Ty K) (u : KSub K V) :
    a.read (fun x => (f x).sub u) = (a.read f).sub u := by
  induction a with
  | hole => rfl
  | arr a b i j => rw [Form.read,Form.read,Con.sub,i,j]

theorem Equations.raise (w : Equations ps n K) (nr : n ≤ r) : Equations ps r K := by
  obtain ⟨f,s,t,d,u,fs,ft,c,h⟩ := w
  have up {v : KSub K K} (e : KSub.Fits n v) : KSub.Fits r v :=
    fun ⦃_⦄ x _ => (e x (LiftSite.bound d x)).mono nr
  exact ⟨f,s,t,fun i hi => Nat.le_trans (d i hi) nr,fun x => (u x).mono nr,up fs,up ft,c,h⟩

theorem Equations.pack (w : Equations ps 1 K) (sz : K.length ≤ 2^n) :
    Equations ps 2 (Packed K n) := by
  obtain ⟨f,s,t,d,u,fs,ft,c,h⟩ := w
  let D : Layout K n := ⟨d,sz⟩
  refine ⟨fun x => (f x).sub D.encode,D.send s,D.send t,packed_bound K n,
    fun x => ((u x).mono (by decide)).sub D.encode_ok,D.send_ok fs,D.send_ok ft,
    D.commutes fs ft c,?_⟩
  intro a b p
  rw [Pairs.Holds,read_sub,read_sub]
  exact Con.Conv.trans (D.simulate s (Form.read.ok u a))
    (((h a b p).sub D.encode).trans (Con.Conv.symm (D.simulate t (Form.read.ok u b))))

theorem room (k : Nat) : k ≤ 2^k := by
  suffices k < 2^k from Nat.le_of_lt this
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- No bound on the order or the number of parameters of the source
solution is imposed. The order-one intermediate is supplied by C331. -/
theorem one_parameter (ps : Pairs X) :
    (∃ r, ps.Solvable r) ↔ ∃ j : Kind, Equations ps 2 [j] := by
  constructor
  · intro h
    obtain ⟨K,w⟩ := equations_iff.mp (Pairs.collapse.mp h)
    exact ⟨_,w.pack (room _)⟩
  · rintro ⟨j,h⟩
    exact ⟨2,equations_iff.mpr ⟨[j],h⟩⟩

theorem small_header (d : Bounded 0 K) : maxArgs K = 0 := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    have h := d j List.mem_cons_self
    have q := ih (fun k a => d k (List.mem_cons_of_mem _ a))
    cases j with
    | star => rw [maxArgs,q]; rfl
    | arr => simp only [Kind.order] at h; omega

/-- The single parameter has n arguments of kind ★ → ★ → ★.
The result kind is ★. There is no further list of proper arguments. -/
theorem binary_family (n : Nat) (hr : 2 ≤ r) :
    Equations [(lhs n,rhs n)] r [bank .star n] := by
  obtain ⟨K,e,h⟩ := ground_family n 0
  have d : Bounded 0 K := by
    obtain ⟨_,_,_,d,_⟩ := h
    exact d
  have w := ((h.raise (by decide : 0 ≤ 1)).pack (n := n) (Nat.le_of_eq e)).raise hr
  rw [Packed,header,small_header d] at w
  exact w

theorem sharp_high (n : Nat) (hr : 2 ≤ r) :
    Minimum (Equations [(lhs n,rhs n)] r) 1 :=
  ⟨⟨_,rfl,binary_family n hr⟩,fun _ e => family_nonempty e⟩

theorem sharp_high_use (hn : 0 < n) (hr : 2 ≤ r) :
    Minimum (Usage (lhs n) (rhs n) r) 1 :=
  ⟨⟨_,rfl,(binary_family n hr).use⟩,fun _ v => usage_nonempty hn v⟩

/-- Exact width as a function of constructor order for a single variable use. -/
theorem minimum_use (hn : 0 < n) (r : Nat) :
    Minimum (Usage (lhs n) (rhs n) r) (if r ≤ 1 then 2^n else 1) := by
  split
  · exact sharp_low_use hn ‹_›
  · exact sharp_high_use hn (by omega)

end TLCA12.Offset.Pattern.Parameter
