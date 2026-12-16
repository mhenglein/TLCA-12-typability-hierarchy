import TLCA12.ParameterAccess

/-! Give each parameter a prefix address. The remaining inputs of
the single register have precisely the kind of that parameter. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

theorem high_reg (a : Nat) : High 2 (Reg a) := by
  induction a with
  | zero => trivial
  | succ a ih =>
    exact ⟨Nat.le_max_left _ _,ih⟩

theorem membership (x : KVar K i) : i ∈ K := by
  induction x with
  | top => exact List.mem_cons_self
  | old x ih => exact List.mem_cons_of_mem _ ih

def Registers (K : List Kind) := ∀ i ∈ K, ∃ a, i = Reg a

theorem Registers.good (u : Registers K) : Sight.Good 2 K := by
  intro i x _
  obtain ⟨a,rfl⟩ := u _ (membership x)
  exact high_reg a

theorem Registers.low (u : Registers K) : Bounded 2 K := by
  intro i w
  obtain ⟨a,rfl⟩ := u _ w
  exact bank_low _ (Nat.zero_le _)

theorem slot_weight (K : List Kind) : weight (slots K) = mass K := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    have e (xs : Items K) :
        weight (K := i::K) (xs.map (fun x => ⟨x.1,.old x.2⟩)) = weight xs := by
      induction xs with
      | nil => rfl
      | cons y ys u => rw [List.map_cons,weight,weight,u];rfl
    rw [slots,weight,e,ih]
    rfl

structure Table (K : List Kind) (n : Nat) where
  regs : Registers K
  tree : Prefix K n
  rows : (slots K).Perm tree.list
  narrow : tree.forks ≤ n*K.length

theorem table_iff (u : Registers K) : Nonempty (Table K n) ↔ mass K ≤ 2^n := by
  rw [← slot_weight]
  constructor
  · rintro ⟨T⟩
    rw [weight_perm T.rows]
    exact T.tree.capacity
  · intro w
    have j (x : Slot K) (_ : x ∈ slots K) : x.1 = Reg (height x) := by
      obtain ⟨a,e⟩ := u _ (membership x.2)
      rw [height,e,args_reg]
    obtain ⟨D,p,v⟩ := Prefix.represent (slots K) j w
    rw [slots_length] at v
    exact ⟨u,D,p,v⟩

end TLCA12.Offset.Pattern.Parameter.Packing
