import TLCA12.ParameterDistinct

/-! One moving action. The right side is literally unchanged.
The two-sided encoding of the right identity is unnecessary here. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {X : Type} {ps : Pairs X} {r n : Nat} {a b : Form X}

def Fixed (ps : Pairs X) (r : Nat) (K : List Kind) :=
  ∃ (f : X → Ty K) (s : KSub K K), Bounded r K ∧ (∀ x, (f x).Fits r) ∧
    KSub.Fits r s ∧ ∀ a b, (a,b) ∈ ps → ((a.read f).sub s).Conv (b.read f)

def FixedUse (a b : Form X) (r : Nat) (K : List Kind) :=
  ∃ (f : X → Ty K) (s : KSub K K), Bounded r K ∧ (∀ x, (f x).Fits r) ∧
    KSub.Fits r s ∧ Ranked r [(a.read f).sub s] (.var 0) (b.read f)

theorem Fixed.forget (u : Fixed ps r K) : Equations ps r K := by
  obtain ⟨f,s,d,h,o,v⟩ := u
  refine ⟨f,s,KSub.identity,d,h,o,fun ⦃_⦄ _ e => e,?_,?_⟩
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · intro a b e
    rw [Pairs.Holds,Con.sub_id]
    exact v _ _ e

theorem Fixed.raise (w : Fixed ps n K) (l : n ≤ r) : Fixed ps r K := by
  obtain ⟨f,s,d,h,o,v⟩ := w
  exact ⟨f,s,fun i p => Nat.le_trans (d i p) l,fun x => (h x).mono l,
    fun ⦃_⦄ x _ => (o x (LiftSite.bound d x)).mono l,v⟩

theorem Fixed.use (p : Fixed [(a,b)] r K) : FixedUse a b r K := by
  obtain ⟨f,s,d,h,o,v⟩ := p
  exact ⟨f,s,d,h,o,(Ranked.var rfl ((Form.read.ok h a).sub o)).conv
    (v _ _ List.mem_cons_self) (Form.read.ok h b)⟩

theorem FixedUse.exposed (h : 0 < n) (p : FixedUse (lhs n) (rhs n) r K) :
    Fixed [(lhs n,rhs n)] r K := by
  obtain ⟨f,s,d,u,o,v⟩ := p
  refine ⟨f,s,d,u,o,?_⟩
  intro a b e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  rw [← Con.sub_id ((rhs n).read f)]
  exact from_use (n := n) h (by rw [Con.sub_id]; exact v)

/-- Encode only the moving action. -/
theorem Fixed.pack (w : Fixed ps 1 K) (sz : K.length ≤ 2^n) :
    Fixed ps 2 (Packed K n) := by
  obtain ⟨f,s,d,u,fs,h⟩ := w
  let D : Layout K n := ⟨d,sz⟩
  refine ⟨fun x => (f x).sub D.encode,D.send s,packed_bound K n,
    fun x => ((u x).mono (by decide)).sub D.encode_ok,D.send_ok fs,?_⟩
  intro a b e
  rw [read_sub,read_sub]
  exact Con.Conv.trans (D.simulate s (Form.read.ok u a)) ((h a b e).sub D.encode)

theorem fixed_cycle (n r : Nat) :
    ∃ K, K.length = 2^n ∧ Fixed [(lhs n,rhs n)] r K := by
  obtain ⟨K,s,a,l,b,u,h,e⟩ := ground_cycle (Nat.pow_pos (by decide : 0 < 2) (n := n)) r
  obtain ⟨f,w,v⟩ := wrap (d := 1) (n := n) u h (by rw [Nat.one_mul]; exact e)
  refine ⟨K,l,f,s,b,w,u,?_⟩
  intro a b z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp z)
  exact v

theorem fixed_binary (n : Nat) (l : 2 ≤ r) :
    Fixed [(lhs n,rhs n)] r [bank .star n] := by
  obtain ⟨K,e,w⟩ := fixed_cycle n 0
  have b : Bounded 0 K := by
    obtain ⟨_,_,b,_⟩ := w
    exact b
  have u := ((w.raise (by decide : 0 ≤ 1)).pack (n := n) (Nat.le_of_eq e)).raise l
  rw [Packed,header,small_header b] at u
  exact u

theorem fixed_minimum (h : 0 < n) (r : Nat) :
    Minimum (FixedUse (lhs n) (rhs n) r) (if r ≤ 1 then 2^n else 1) := by
  split
  · obtain ⟨K,l,e⟩ := fixed_cycle n r
    exact ⟨⟨K,l,e.use⟩,fun _ p => family_lower ‹_› (p.exposed h).forget⟩
  · exact ⟨⟨_,rfl,(fixed_binary n (by omega : 2 ≤ r)).use⟩,
      fun _ p => family_nonempty (p.exposed h).forget⟩

end TLCA12.Offset.Pattern.Parameter
