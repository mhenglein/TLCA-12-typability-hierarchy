import TLCA12.CostRepeat

/-!
A single beta redex. Only variable occurrences on the application tree
of the numeral body are replaced. The proof path visits at most one
inserted derivation, however many occurrences there are.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

theorem Proof.shift (p : Proof r H q Γ t A) (f : Nat → Nat)
    (ok : ∀ i B, Γ[i]? = some B → Δ[f i]? = some B) :
    Proof r H q Δ (t.ren f) A := by
  induction p generalizing f with
  | var e k => exact .var (ok _ _ e) k
  | ap _ _ l a b => exact .ap (a _ ok) (b _ ok) l
  | lam _ k b =>
    apply Proof.lam _ k
    apply b (Tm.up f)
    intro i B hi
    cases i with
    | zero => exact hi
    | succ i => exact ok i B hi
  | gen _ k l b =>
    apply Proof.gen _ k l
    apply b f
    intro i B hi
    simp only [OCtx.wk,List.getElem?_map,Option.map_eq_some_iff] at hi ⊢
    obtain ⟨X,hX,rfl⟩ := hi
    exact ⟨_,ok _ _ hX,rfl⟩
  | inst u _ k l b => exact .inst u (b _ ok) k l
  | conv _ e k b => exact .conv (b _ ok) e k

private theorem putWitness {j : Nat} (p : Proof r H q Γ (witness j) A) :
    Proof r H q (B :: C :: Γ) (witness j) A := by
  have w : (witness j).ren (fun i => i+2) = witness j := by
    simp only [witness,Tm.ren,seed_ren,tail_ren]
    rfl
  rw [← w]
  exact p.shift _ (by intros; assumption)

private def replace (i : Nat) (m : Tm) : Tm → Tm
  | .var j => if j = i then m else .var j
  | .ap f x => .ap (replace i m f) (replace i m x)
  | .lam t => .lam t

private theorem patch {m : Tm} (p : Proof r H q Γ t A)
    (e : Γ[i]? = some B) (b : Proof r H n Γ m B) :
    Proof r H (n+q) Γ (replace i m t) A := by
  induction p with
  | @var V Γ q j a hx ha =>
    rw [replace]
    split
    · subst j
      rw [e] at hx
      cases hx
      exact b.weaken (Nat.le_refl _) (Nat.le_add_right ..)
    · exact .var hx ha
  | ap _ _ cost f x => exact .ap (f e b) (x e b) cost
  | lam body fit => exact .lam (body.weaken (Nat.le_refl _) (Nat.le_add_left ..)) fit
  | gen _ k l h =>
    exact .gen (h (by simp [OCtx.wk,e]) (b.ren KRen.wk)) k l
  | inst u _ k l h => exact .inst u (h e b) k l
  | conv _ eq k h => exact .conv (h e b) eq k

private theorem replaceRep (m : Tm) (k : Nat) :
    replace 1 m (rep (.var 1) (.var 0) k) = rep m (.var 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Tm.ap m) ih

def initial (q H : Nat) := Nat.repeat (grow q) 4 H

def family (j n : Nat) := Tm.ap (num (n+2)) (witness j)

/-- Open the numeral once. The argument can be inserted even when a
conversion is required at the domain of the numeral. -/
theorem expand {j : Nat} (h : Proof r H q Γ (family j n) A) :
    ∃ (Δ : OCtx V) (B : Con V .star),
      Proof r (initial q H) (q+q) Δ (rep (witness j) (.var 0) (n+2)) B := by
  obtain ⟨P,Q,hnum,hm,_⟩ := h.application
  unfold num at hnum
  cases hnum.view with
  | quant e => exact False.elim e.arr_all
  | @arrow _ _ _ _ U _ e hu body =>
    obtain ⟨D,R,hr⟩ := body.view.forget
    have cast : Proof r (grow q H) q Γ (witness j) U := .conv hm e.arr_inj.1 hu
    have lift : Proof r (initial q H) q (D :: U :: Γ) (witness j) U :=
      (putWitness cast).weaken (Nat.le_trans base_le (Nat.le_trans base_le base_le)) (Nat.le_refl _)
    have hfix := patch hr (i := 1) rfl lift
    rw [replaceRep] at hfix
    exact ⟨_,_,hfix⟩

def start (q H : Nat) := payload (q+q) (initial q H)
def charge (q H : Nat) := stepCost (q+q) (initial q H)

/-- No restriction on the final type, constructor variables or conversions. -/
theorem lower {j : Nat} (h : Proof r H q Γ (family j n) A) :
    tower (j+1) n + 1 ≤ tower r (start q H + (n+1)*charge q H) := by
  obtain ⟨_,_,p⟩ := expand h
  exact unrolled p

end TLCA12.Cost
