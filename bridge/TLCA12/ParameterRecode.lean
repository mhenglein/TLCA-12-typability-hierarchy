import TLCA12.ParameterTreeBill

/-! Pack a two-action witness into one register. All equations use
the same map. Count both new columns without sharing. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

variable {c : Nat} {s t : KSub K K}

theorem at_one {S T : KSub (ctx n) (ctx n)}
    (u : KSub.Fits 2 S) (v : KSub.Fits 2 T)
    (b : MaxImage c S) (d : MaxImage c T)
    (e : ∀ ⦃i⦄ (x : KVar (ctx n) i), ((S x).sub T).Conv ((T x).sub S)) :
    Machine n c S T := by
  have y (i) (l : i ∈ ctx n) : i = Reg n := List.mem_singleton.mp l
  refine ⟨?_,?_,u,v,fun ⦃_⦄ x => ⟨b x,d x⟩,e,fun i h => ⟨n,Nat.le_refl _,y i h⟩⟩
  · intro i l
    rw [y _ l]
    exact bank_low _ (Nat.zero_le _)
  · intro i l
    rw [y _ l,header_size]
    exact Nat.le_refl _

theorem Table.recode (D : Table K m) (h : Machine q c s t) :
    Machine m (Table.price m K.length c) (D.send s) (D.send t) :=
  at_one (D.send_ok h.left) (D.send_ok h.right)
    (D.entire (fun ⦃_⦄ x => (h.price x).1)) (D.entire (fun ⦃_⦄ x => (h.price x).2))
    (D.square h.left h.right h.comm)

theorem Table.filling (D : Table K m) {A : Ty K} (o : Light r A) :
    Light (r*(6*m+1)) (A.sub D.encode) := by
  refine ⟨o.1.sub D.encode_ok,?_⟩
  have l := Nat.mul_le_mul_right (6*m+1) o.2
  have p := spend A D.encoding (Nat.succ_pos _)
  rw [Nat.succ_mul] at l
  omega

theorem pack (h : Machine q c s t) (z : mass K ≤ 2^m) {f : Nat → Ty K}
    (o : ∀ i, Light r (f i)) (e : Pairs.Holds f s t (lhs n) (rhs n)) :
    ∃ (S T : KSub (ctx m) (ctx m)) (g : Nat → Ty (ctx m)),
      Machine m (Table.price m K.length c) S T ∧
      (∀ i, Light (r*(6*m+1)) (g i)) ∧ Pairs.Holds g S T (lhs n) (rhs n) := by
  have u : Registers K := by
    intro i w
    obtain ⟨a,_,p⟩ := h.registers _ w
    exact ⟨a,p⟩
  obtain ⟨D⟩ := (table_iff u).mpr z
  exact ⟨D.send s,D.send t,fun i => (f i).sub D.encode,D.recode h,
    fun i => D.filling (o i),(D.pattern _ _ (fun i => (o i).1) h.left h.right).mpr e⟩

end TLCA12.Offset.Pattern.Parameter.Packing
