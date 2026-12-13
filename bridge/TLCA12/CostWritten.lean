import TLCA12.CostGap

/-!
A concrete unshared proof-tree measure. Write each sequent in full,
with both contexts, raw subject and raw result, and a rule tag.
Instantiation also writes its constructor argument. A variable index
is one symbol. We charge no conversion certificate.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

def kinds : Kind → Nat
  | .star => 1
  | .arr i j => kinds i + kinds j + 1

def size : {V : List Kind} → {k : Kind} → Con V k → Nat
  | _, _, .var _ => 1
  | _, _, .ap f x => size f + size x + 1
  | _, .arr j _, .lam t => kinds j + size t + 1
  | _, _, .arr a b => size a + size b + 1
  | _, _, .all j a => kinds j + size a + 1

def line (Γ : OCtx V) (t : Tm) (A : Con V .star) :=
  (V.map kinds).sum + (Γ.map size).sum + t.nodes + size A + 1

theorem kind_le (j : Kind) : kindCost j ≤ kinds j := by
  induction j with
  | star => exact Nat.le_refl _
  | arr i j _ ih => rw [kindCost,kinds]; omega

theorem depth_le (a : Con V j) : height a ≤ size a := by
  induction a <;> simp only [height,size] <;> omega

inductive Written (r : Nat) :
    {V : List Kind} → OCtx V → Tm → Con V .star → Nat → Prop where
  | var {V : List Kind} {Γ : OCtx V} {i A} :
      Γ[i]? = some A → A.Fits r → Written r Γ (.var i) A (line Γ (.var i) A)
  | ap {V : List Kind} {Γ : OCtx V} {f x A B m n} :
      Written r Γ f (.arr A B) m → Written r Γ x A n →
      Written r Γ (.ap f x) B (m+n+line Γ (.ap f x) B)
  | lam {V : List Kind} {Γ : OCtx V} {t A B n} :
      Written r (A :: Γ) t B n → A.Fits r →
      Written r Γ (.lam t) (.arr A B) (n+line Γ (.lam t) (.arr A B))
  | gen {V : List Kind} {Γ : OCtx V} {t j n} {A : Con (j :: V) .star} :
      Written r (Γ.wk j) t A n → j.order ≤ r →
      Written r Γ t (.all j A) (n+line Γ t (.all j A))
  | inst {V : List Kind} {Γ : OCtx V} {t j n} {A : Con (j :: V) .star} (b : Con V j) :
      Written r Γ t (.all j A) n → b.Fits r →
      Written r Γ t (A.openAt b) (n+size b+line Γ t (A.openAt b))
  | conv {V : List Kind} {Γ : OCtx V} {t A B n} :
      Written r Γ t A n → Con.Conv A B → B.Fits r → Written r Γ t B (n+line Γ t B)

theorem Written.result (p : Written r Γ t A n) : size A ≤ n := by
  cases p <;> unfold line <;> omega

theorem Written.charged (p : Written r Γ t A n) : Proof r n n Γ t A := by
  induction p with
  | var e f => exact .var e f
  | ap _ arg hf hx =>
    have h := Nat.le_trans (depth_le _) arg.result
    exact .ap (hf.weaken (by omega) (by omega)) (hx.weaken (by omega) (by omega)) (by omega)
  | lam _ k ih => exact .lam (ih.weaken (by omega) (by omega)) k
  | @gen V Γ t i n U _ k ih =>
    have h : 1 ≤ line Γ t (.all i U) := by unfold line; omega
    have l : kindCost i ≤ line Γ t (.all i U) := by
      have := kind_le i
      rw [line,size]
      omega
    exact (Proof.gen (ih.weaken (d := n+line Γ t (.all i U)) (by omega)
      (Nat.le_refl _)) k (by omega)).weaken (Nat.le_refl _) (by omega)
  | @inst V Γ t i n U b _ k ih =>
    have l := depth_le b
    have h : 1 ≤ line Γ t (U.openAt b) := by unfold line; omega
    exact (Proof.inst b (ih.weaken (d := n+size b+line Γ t (U.openAt b)) (by omega)
      (Nat.le_refl _)) k (by omega)).weaken (Nat.le_refl _) (by omega)
  | conv _ e k ih => exact .conv (ih.weaken (by omega) (by omega)) e k

theorem writable : Ranked r Γ t A ↔ ∃ n, Written r Γ t A n := by
  refine ⟨?_,fun ⟨_,p⟩ => p.charged.ranked⟩
  intro h
  induction h with
  | var e k => exact ⟨_,.var e k⟩
  | ap _ _ hf hx =>
    obtain ⟨_,f⟩ := hf
    obtain ⟨_,x⟩ := hx
    exact ⟨_,.ap f x⟩
  | lam _ k ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.lam p k⟩
  | gen _ k ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.gen p k⟩
  | inst b _ k ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.inst b p k⟩
  | conv _ e k ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.conv p e k⟩

theorem writtenLower {g m : Nat} (p : Written r Γ (family (r+g) (scale m)) A n) :
    tower (g+1) m < n := by
  simpa using separation p.charged

end TLCA12.Cost
