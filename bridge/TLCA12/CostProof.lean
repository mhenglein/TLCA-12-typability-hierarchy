import FomegaCollapse

/-!
Size of explicit Curry proofs, measured before constructor reduction.

H bounds selected written payloads. q counts universal introduction and
elimination nodes on a path. We leave conversion entirely uncharged.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

def kindCost : Kind → Nat
  | .star => 1
  | .arr _ j => kindCost j + 1

theorem dummyHeight (V : List Kind) (j : Kind) :
    height (Con.dummy V j) = kindCost j := by
  induction j generalizing V with
  | star => rfl
  | arr i j _ ih => rw [Con.dummy, height, ih, kindCost]

/-- Exactly the six rules of Ranked. At an application charge the
domain. At a quantifier rule charge the kind or the instantiation. -/
inductive Proof (r H : Nat) : Nat → {V : List Kind} → OCtx V → Tm → Con V .star → Prop where
  | var {V : List Kind} {Γ : OCtx V} {q i A} :
      Γ[i]? = some A → A.Fits r → Proof r H q Γ (.var i) A
  | ap {V : List Kind} {Γ : OCtx V} {q f x A B} :
      Proof r H q Γ f (.arr A B) → Proof r H q Γ x A → height A ≤ H →
      Proof r H q Γ (.ap f x) B
  | lam {V : List Kind} {Γ : OCtx V} {q t A B} :
      Proof r H q (A :: Γ) t B → A.Fits r → Proof r H q Γ (.lam t) (.arr A B)
  | gen {V : List Kind} {Γ : OCtx V} {q t j} {A : Con (j :: V) .star} :
      Proof r H q (Γ.wk j) t A → j.order ≤ r → kindCost j ≤ H →
      Proof r H (q+1) Γ t (.all j A)
  | inst {V : List Kind} {Γ : OCtx V} {q t j} {A : Con (j :: V) .star} (b : Con V j) :
      Proof r H q Γ t (.all j A) → b.Fits r → height b ≤ H →
      Proof r H (q+1) Γ t (A.openAt b)
  | conv {V : List Kind} {Γ : OCtx V} {q t A B} :
      Proof r H q Γ t A → Con.Conv A B → B.Fits r → Proof r H q Γ t B

variable {V W Z : List Kind} {j : Kind} {r H q d n : Nat} {Γ Δ : OCtx V}
  {A B : Con V .star} {t : Tm} {σ : KSub V W}

theorem Proof.ranked (p : Proof r H q Γ t A) : Ranked r Γ t A := by
  induction p with
  | var e h => exact .var e h
  | ap _ _ _ f x => exact .ap f x
  | lam _ h b => exact .lam b h
  | gen _ h _ b => exact .gen b h
  | inst a _ h _ b => exact .inst a b h
  | conv _ e h b => exact .conv b e h

theorem Proof.weaken (p : Proof r H q Γ t A) (h : H ≤ d) (k : q ≤ n) :
    Proof r d n Γ t A := by
  induction p generalizing n with
  | var e f => exact .var e f
  | ap _ _ l f x => exact .ap (f k) (x k) (Nat.le_trans l h)
  | lam _ a b => exact .lam (b k) a
  | gen _ a l b =>
    cases n with
    | zero => contradiction
    | succ _ => exact .gen (b (Nat.le_of_succ_le_succ k)) a (Nat.le_trans l h)
  | inst u _ a l b =>
    cases n with
    | zero => contradiction
    | succ _ => exact .inst u (b (Nat.le_of_succ_le_succ k)) a (Nat.le_trans l h)
  | conv _ e a b => exact .conv (b k) e a

/-- No restriction is placed on the existence of a derivation. -/
theorem adequate : Ranked r Γ t A ↔ ∃ H q, Proof r H q Γ t A := by
  refine ⟨?_,fun ⟨_,_,p⟩ => p.ranked⟩
  intro h
  induction h with
  | var e f => exact ⟨0,0,.var e f⟩
  | @ap _ _ _ _ U _ _ _ f x =>
    obtain ⟨a,m,p⟩ := f
    obtain ⟨b,n,u⟩ := x
    exact ⟨max (height U) (max a b),max m n,
      .ap (p.weaken (by omega) (by omega)) (u.weaken (by omega) (by omega)) (by omega)⟩
  | lam _ f ih =>
    obtain ⟨H,q,p⟩ := ih
    exact ⟨H,q,.lam p f⟩
  | @gen _ _ _ i _ _ hi ih =>
    obtain ⟨H,q,p⟩ := ih
    exact ⟨max H (kindCost i),q+1,.gen (p.weaken (by omega) (Nat.le_refl _)) hi (by omega)⟩
  | inst b _ f ih =>
    obtain ⟨H,q,p⟩ := ih
    exact ⟨max H (height b),q+1,.inst b (p.weaken (by omega) (Nat.le_refl _)) f (by omega)⟩
  | conv _ e f ih =>
    obtain ⟨H,q,p⟩ := ih
    exact ⟨H,q,.conv p e f⟩

def Shallow (d : Nat) (σ : KSub V W) := ∀ ⦃i⦄ (x : KVar V i), height (σ x) ≤ d

theorem Shallow.lift (h : Shallow d σ) (i : Kind) : Shallow d (σ.lift i) := by
  intro k x
  cases x with
  | top => exact Nat.zero_le _
  | old y => simpa only [KSub.lift,ren_height] using h y

theorem shallowFirst {u : Con V j} (h : height u ≤ d) : Shallow d (KSub.first u) := by
  intro k x
  cases x with
  | top => exact h
  | old => exact Nat.zero_le _

theorem Proof.sub (p : Proof r H q Γ t A) (f : KSub.Fits r σ) (b : Shallow d σ) :
    Proof r (H+d) q (Γ.map (Con.sub σ)) t (A.sub σ) := by
  induction p generalizing W with
  | var e ha => exact .var (by simp [e]) (ha.sub f)
  | ap _ _ l ih jh =>
    exact .ap (ih f b) (jh f b) (Nat.le_trans (sub_height _ _ b) (Nat.add_le_add_right l _))
  | lam _ ha ih => exact .lam (ih f b) (ha.sub f)
  | gen _ hj l ih =>
    apply Proof.gen _ hj (by omega)
    simpa only [OCtx.sub_wk] using ih (f.lift _) (b.lift _)
  | inst u _ hu l ih =>
    rw [Con.sub_open]
    exact .inst _ (ih f b) (hu.sub f) (Nat.le_trans (sub_height u _ b) (Nat.add_le_add_right l _))
  | conv _ e ha ih => exact .conv (ih f b) (e.sub _) (ha.sub f)

theorem Proof.ren (p : Proof r H q Γ t A) (ρ : KRen V W) :
    Proof r H q (Γ.map (Con.ren ρ)) t (A.ren ρ) := by
  have e : @Con.ren V W .star ρ = Con.sub ρ.toSub := funext (fun U => U.ren_eq_sub ρ)
  rw [e]
  exact p.sub (d := 0) (fun ⦃_⦄ _ h => h) (fun ⦃_⦄ _ => Nat.zero_le _)

end TLCA12.Cost
