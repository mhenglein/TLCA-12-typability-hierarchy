import TLCA12.Cost

/-!
Height in the saturated order-one presentation. This argument uses
Peng's bounded generation and truncation lemmas at the witness calls.
The relation Open packages a result that can be finished at *any*
following link, or extended once more.
-/
namespace TLCA12.Tower
open FomegaCollapse Tm Lower

variable {V W : World} {H j n i : Nat} {A R : Ty V} {Γ : Ctx V} {x : Tm}

private theorem tailSlot (j : Nat) (f : Tm) (i : Nat) :
    (Tm.tail j f).Uses i ↔ f.Uses i := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Tm.tail,ih]
    have empty : ¬ (seed j).Uses i := by cases j <;> simp [seed,Tm.Uses,Tm.K,D]
    exact or_iff_left empty

private theorem focus {D T : Ty V} (h : Has (D :: T :: Γ) (Tm.tail j (.var 1)) A) :
    Has [T] (Cost.test j 0) A := by
  have f : ∀ k B, (D :: T :: Γ)[k]? = some B → (Tm.tail j (.var 1)).Uses k →
      [T][(fun _ => 0) k]? = some B := by
    intro k B e u
    have one : 1 = k := (tailSlot j _ _).mp u
    subst k
    exact e
  change Has [T] (Tm.tail j (.var 0)) A
  simpa only [Tm.tail_ren,Tm.ren] using h.reindex (fun _ => 0) f

def Open (j n d : Nat) (R : Ty V) : Prop :=
  ∃ (W : World) (T B : Ty W), Root T R ∧ B.ht ≤ d ∧ Has [T] (Cost.test j n) B

def Done (j n d : Nat) : Prop :=
  ∃ (W : World) (B : Ty W), B.ht ≤ d ∧ Has [] (Tm.tail j (chain j n)) B

/-- Each use of the shared variable supplies a first test. With a test
from the inner calls it also supplies *both* a finish and an extension. -/
private theorem choices (w : Supply V) (ok : 2 ≤ H) (who : Γ[i]? = some A)
    (implementation : BHas H [] (witness j) A)
    (call : BHas (H*H) Γ (.ap (.var i) x) R) :
    ∃ (U : World) (ρ : Ren V U) (P : Ty U),
      BHas (H*H) (Γ.map (Ty.ren ρ)) x P ∧ Open j 0 (H^5) R ∧
      ∀ a d, Open j a d P → Done j a (d*H^5) ∧ Open j (a+1) (d*H^5) R := by
  obtain ⟨U,ρ,P,Q,hf,hx,liftRoot⟩ := call.open_ap
  have bounds : P.ht ≤ H*H ∧ Q.ht ≤ H*H := by
    have f := hf.ht
    rw [Ty.ht] at f
    omega
  have pair : 2 ≤ H*H := Nat.le_trans ok (Nat.le_mul_of_pos_right H (by omega))
  have op := hf.has.var_origin (i := i) (by simp [who]) (implementation.ren ρ).origin
  have inner := op.inv_lam pair (by simp) bounds.1 bounds.2
  obtain ⟨Z,σ,T,_,root,h⟩ := inner.origin.open_lam pair (by simpa using bounds.1) bounds.2
  have z := shifted (shifted w ρ) σ
  have power : H*(H*H)*(H*H) = H^5 := by simp [Nat.pow_succ,Nat.mul_assoc]
  rw [power] at h
  obtain ⟨_,_,three⟩ := h.view_lam z
  obtain ⟨C,_,two,tail⟩ := three.view_ap z
  obtain ⟨_,_,one,move⟩ := two.view_ap z
  obtain ⟨_,_,_,init⟩ := one.view_ap z
  have anchor := liftRoot root
  refine ⟨U,ρ,P,hx,⟨Z,T,C,anchor,tail.ht,focus tail.has⟩,?_⟩
  rintro a d ⟨W,F,B,prev,depth,typing⟩
  have need := prev.ren σ
  have enough : 2 ≤ H^5 := Lower.two_pow ok (by decide)
  constructor
  · obtain ⟨s,cost,seedTerm⟩ := Lower.head_step enough z (i := 2) rfl init need
    have base : Has [] (Tm.seed j) (F.sub s) :=
      seedTerm.crop (n := 0) (by cases j <;> simp [Tm.seed,Tm.K,Tm.D,Tm.Below])
    refine ⟨Z,B.sub s,Nat.le_trans (Ty.ht_sub cost B) (Nat.mul_le_mul_right _ depth),?_⟩
    rw [← Cost.test_start]
    exact (typing.sub s).single base
  · obtain ⟨s,cost,squareTerm⟩ := Lower.head_step enough z (i := 2) rfl move need
    refine ⟨Z,T,B.sub s,anchor,Nat.le_trans (Ty.ht_sub cost B) (Nat.mul_le_mul_right _ depth),?_⟩
    rw [← Cost.test_step]
    exact (typing.sub s).single (Lower.square_only squareTerm)

private theorem applications (w : Supply V) (ok : 2 ≤ H) (who : Γ[i]? = some A)
    (implementation : BHas H [] (witness j) A)
    (h : BHas (H*H) Γ (rep (.var i) x (n+1)) R) :
    Open j n ((H^5)^(n+1)) R ∧ (∀ k, n = k+1 → Done j k ((H^5)^(n+1))) := by
  induction n generalizing V with
  | zero =>
    obtain ⟨_,_,_,_,open0,_⟩ := choices w ok who implementation h
    exact ⟨by simpa using open0,fun _ e => by contradiction⟩
  | succ n ih =>
    obtain ⟨_,ρ,_,arg,_,both⟩ := choices w ok who implementation h
    have prev := (ih (shifted w ρ) (by simp [who]) (implementation.ren ρ) arg).1
    obtain ⟨done,next⟩ := both _ _ prev
    rw [Nat.pow_succ (H^5) (n+1)]
    exact ⟨next,fun k e => Nat.succ.inj e ▸ done⟩

theorem extract (h : BHas H [] (Cost.family j n) A) : Done j n (H^(5*(n+2))) := by
  let u : World := fun k => Option (V k)
  let ρ : Ren V u := fun ⦃_⦄ x => some x
  let w : Supply u := fun _ => none
  have extended : BHas H [] (.ap (num (n+2)) (witness j)) (A.ren ρ) := h.ren ρ
  obtain ⟨P,_,numeral,op⟩ := extended.view_ap w
  have ok : 2 ≤ H := by
    have hh := numeral.ht
    have := P.ht_pos
    rw [Ty.ht] at hh
    omega
  obtain ⟨_,_,hbody⟩ := (numeral.inv_lam ok (by simp)).view_lam w
  rw [Nat.pow_mul]
  exact (applications w ok (i := 1) rfl op hbody).2 n rfl

theorem lower (h : HeightAt 1 (Cost.family j n) H) :
    Spine.tower (j+1) n + 2 ≤ H^(5*(n+2)) := by
  obtain ⟨_,_,typing⟩ := height_one_iff.mp h
  obtain ⟨_,_,bound,term⟩ := extract typing
  exact Nat.le_trans (Has.chain_tail_height term) bound

private theorem nodes_ren (f : Tm) (ρ : Nat → Nat) :
    (f.ren ρ).nodes = f.nodes := by
  induction f generalizing ρ with
  | var => rfl
  | ap f x ihf ihx => simp [Tm.ren, Tm.nodes, ihf, ihx]
  | lam f ih => simp [Tm.ren, Tm.nodes, ih]

private theorem square_nodes (f : Tm) :
    (Tm.square f).nodes = 2 * f.nodes + 4 := by
  simp [Tm.square, Tm.nodes, nodes_ren]
  omega

private theorem tail_nodes_succ (r : Nat) (f : Tm) :
    (Tm.tail (r + 1) f).nodes = f.nodes + 8 * r + 4 := by
  induction r generalizing f with
  | zero => simp [Tm.tail, Tm.nodes, Tm.seed, Tm.K]
  | succ r ih =>
      rw [Tm.tail, ih]
      simp [Tm.nodes, Tm.seed, Tm.D]
      omega

private theorem witness_nodes_zero :
    (Tm.witness 0).nodes = 21 := by
  simp [Tm.witness, Tm.nodes, Tm.seed, Tm.K, Tm.tail, square_nodes]

private theorem witness_nodes_succ (r : Nat) :
    (Tm.witness (r + 1)).nodes = 8 * r + 29 := by
  simp [Tm.witness, Tm.nodes, Tm.seed, Tm.D, square_nodes,
    tail_nodes_succ]
  omega

theorem size (j n : Nat) : (Cost.family j n).nodes = 2*n+8*j+29 := by
  cases j <;> simp [Cost.family,Tm.nodes,Tm.num_size,witness_nodes_zero,witness_nodes_succ] <;> omega

theorem form (j n : Nat) :
    (Cost.family j n).Below 0 ∧
    ∃ b x, Cost.family j n = .ap (.lam b) x ∧ b.Normal ∧ x.Normal := by
  exact ⟨⟨num_closed _,Tm.witness_closed j⟩,_,_,rfl,
    by simpa [Tm.num,Tm.Normal] using Tm.num_normal (n+2),Tm.witness_normal _⟩

open Spine Cost

private theorem scaling (g m : Nat) :
    m ≤ tower g m ∧ scale (tower g m) ≤ tower g (scale m) := by
  induction g with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ g ih =>
    rw [tower_succ,tower_succ]
    refine ⟨Nat.le_trans ih.1 (Nat.le_of_lt Nat.lt_two_pow_self),?_⟩
    have hp : 1 ≤ 2^tower g m := Nat.pow_pos (by decide)
    calc
      scale (2^tower g m) ≤ 2^(7+tower g m) := by
        rw [Nat.pow_add]
        unfold scale
        omega
      _ ≤ 2^tower g (scale m) := by
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.le_trans (by unfold scale; omega) ih.2

theorem high {m : Nat} (hj : 1 ≤ j) (h : HeightAt 1 (family j (scale m)) H) :
    tower (j+1) m < H := by
  cases j with
  | zero => contradiction
  | succ g =>
    have bound := lower h
    apply Nat.lt_of_not_ge
    intro small
    let z := tower g m
    obtain ⟨mz,lim⟩ := scaling g m
    have zx : z < 2^z := Nat.lt_two_pow_self
    have coeff : 5*(scale m+2) ≤ 2^(9+z) := by
      rw [Nat.pow_add]
      unfold scale z at *
      omega
    have upper : H^(5*(scale m+2)) ≤ tower (g+1+1) (scale m) := by
      apply Nat.le_trans (Nat.pow_le_pow_left small _)
      rw [tower_succ,tower_succ (g+1) (scale m),← Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [tower_succ,tower_succ]
      apply Nat.le_trans (Nat.mul_le_mul_left _ coeff)
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_trans (by unfold scale z; omega) lim
    omega

/-- Fix j first, so the source bound is independent of the length.
The lower bound even holds for the least attainable height at order one. -/
theorem heightGap (j : Nat) (hj : 1 ≤ j) :
    ∃ h, ∀ m, HeightAt (j+1) (family j (scale m)) h ∧
      ∃ H, LeastHeight 1 (family j (scale m)) H ∧ tower (j+1) m < H := by
  obtain ⟨h,upper⟩ := uniform_iteration (Positive.witness j) normalHeight
  refine ⟨h,fun m => ⟨⟨_,_,upper (scale m + 2)⟩,?_⟩⟩
  obtain ⟨_,_,_,proof⟩ := firstOrder j (scale m)
  obtain ⟨b,hb⟩ := proof.ranked.measured normalHeight
  have ok : HeightAt 1 (family j (scale m)) b := ⟨_,_,hb⟩
  obtain ⟨H,least⟩ := ok.least
  exact ⟨H,least,high hj least.1⟩

end TLCA12.Tower
