import TLCA12.LongPathTerm

/-! Expose both calls at any selected slot, keeping the domain of
the shared parameter fixed. The cost is linear in the initial
depth for fixed arity and quantifier budget. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Spine Cost

variable {V : List Kind} {Γ : OCtx V} {r q H j n i : Nat}
  {A : Con V .star} {a b c : Tm}

def block (q H : Nat) := grow q (grow q (grow q H))

def charge (q : Nat) : Nat → Nat → Nat
  | 0, H => H
  | n+1, H => charge q n (block q H)

theorem base (q n H : Nat) : H ≤ charge q n H := by
  induction n generalizing H with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have le : H ≤ block q H := Nat.le_trans base_le (Nat.le_trans base_le base_le)
    exact Nat.le_trans le (ih _)

theorem scale (q n H : Nat) : charge q n H = charge q n 1 * H := by
  induction n generalizing H with
  | zero => simp [charge]
  | succ n ih =>
    rw [charge,charge,ih (block q H),ih (block q 1),Nat.mul_assoc]
    simp only [block,grow,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]

theorem splitThree (p : Proof r H q Γ (triple a b c) A) :
    ∃ U W T, Proof r (block q H) q Γ a U ∧ Proof r (block q H) q Γ b W ∧
      Proof r (block q H) q Γ c T ∧ height T ≤ block q H := by
  obtain ⟨T,_,ab,hc,ht⟩ := p.application
  obtain ⟨_,_,ka,hb,_⟩ := ab.application
  obtain ⟨_,_,_,ha,_⟩ := ka.application
  have le : grow q H ≤ block q H := Nat.le_trans base_le base_le
  exact ⟨_,_,T,ha,hb.weaken base_le (Nat.le_refl _),
    hc.weaken le (Nat.le_refl _),Nat.le_trans ht le⟩

theorem inspect (p : Proof r H q Γ (calls j n) A) (h : i < n) :
    ∃ U W, Proof r (charge q n H) q Γ (.ap (.var (i+2)) (Tm.seed j)) U ∧
      Proof r (charge q n H) q Γ (.ap (.var (i+2)) (Tm.square (.var 1))) W := by
  induction n generalizing H A with
  | zero => omega
  | succ n ih =>
    obtain ⟨U,W,_,a,b,c,_⟩ := splitThree p
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|lt
    · subst i
      exact ⟨U,W,a.weaken (base q n _) (Nat.le_refl _),
        b.weaken (base q n _) (Nat.le_refl _)⟩
    · exact ih c lt

def span (q H : Nat) := q*H + q*grow q H

structure Window (r j q H : Nat) (Γ : OCtx V) (A : Con V .star) (W : List Kind) where
  domain : Con W .star
  fits : domain.Fits r
  source : Origin r domain 0 A
  last : Con W .star
  cost : height last ≤ H
  finish : Ranked r [domain] (Tm.tail j (.var 0)) last
  start : ∀ {i : Nat} {B : Con V .star} {L : List Kind} {P : Con L .star},
    Γ[i]? = some B → P.Fits r → Origin r P (q*H) B →
    ∃ s : KSub L W, KSub.Fits r s ∧ Shallow (span q H) s ∧
      Ranked r [] (Tm.seed j) (P.sub s)
  move : ∀ {i : Nat} {B : Con V .star} {L : List Kind} {P : Con L .star},
    Γ[i]? = some B → P.Fits r → Origin r P (q*H) B →
    ∃ s : KSub L W, KSub.Fits r s ∧ Shallow (span q H) s ∧
      Ranked r [domain] (Tm.square (.var 0)) (P.sub s)

end TLCA12.Offset.LongPath
