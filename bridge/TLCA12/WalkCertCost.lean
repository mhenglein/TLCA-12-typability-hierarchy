import TLCA12.WalkCertProfiles

/-! At one fixed profile, only the projection offsets and constant
values vary. Either a constant can always affect the result, or the
projection offsets it dominates suffice to bound it up to a fixed
multiplicative factor. These properties avoid explicit coefficients. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response.Scale
open FomegaCollapse Spine
variable {K : List Kind} {i j k : Kind} {I : Type}

abbrev Val := State → Nat

def Varies (a : Val) := ∀ x, ∃ y, x.1 = y.1 ∧ a x ≠ a y
def Same (a : Val) := ∀ x y, x.1 = y.1 → a x = a y
def Uses (a : Val) (i : Nat) := ∀ x, x.1 i ≤ a x

def Cost (m : Nat) (a : Val) :=
  Varies a ∨ (Same a ∧ ∀ b : Val, (∀ i < m, Uses a i → Uses b i) →
    ∃ C, ∀ x, Le C (a x) (b x))

theorem add_eq {x y a b : Nat} (h : x = y) (u : a = b) : x+a = y+b := by rw [h,u]

theorem increase {C a b d : Nat} (h : Le C a b) (e : d ≤ b+1) :
    Le (C+1) (a+d) b := by
  unfold Le at *
  rw [Nat.succ_mul (C+1)]
  omega

theorem add_cost {m} {a : Val} (h : Cost m a) (c : Val) (s : Same c)
    (d : ∀ b, (∀ i < m, Uses (fun x => a x + c x) i → Uses b i) →
      ∀ x, c x ≤ b x + 1) :
    Cost m (fun x => a x + c x) := by
  rcases h with v|⟨u,g⟩
  · left
    intro x
    obtain ⟨y,e,n⟩ := v x
    exact ⟨y,e,by dsimp; rw [s x y e]; exact fun t => n (Nat.add_right_cancel t)⟩
  right
  refine ⟨fun x y q => add_eq (u x y q) (s x y q),fun b p => ?_⟩
  obtain ⟨C,f⟩ := g b (fun i l z => p i l (fun x => Nat.le_trans (z x) (Nat.le_add_right ..)))
  exact ⟨C+1,fun x => increase (f x) (d b p x)⟩

def budget (m : Nat) : Family State where
  rel := Cost m
  base := .inr ⟨fun _ _ _ => rfl,fun b _ =>
    ⟨0,fun x => by simp [Le]⟩⟩
  succ := fun h => add_cost h (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => by omega)

theorem cost {f : Dom k} (e : k.order ≤ 2) (g : Good k f)
    {h : Plan k} (l : h ∈ plans k 0) :
    Cost (0 + arity k) (fun x => read k f (h x)) := by
  let R := budget (0 + arity k)
  apply R.apply (g R)
  apply plan_input R e l id
  · intro j u a p
    apply add_cost p (fun x => x.1 j) (fun _ _ b => congrFun b j)
    intro b r x
    exact Nat.le_succ_of_le (r j u (fun _ => Nat.le_add_left ..) x)
  · intro j _
    exact .inl fun x => ⟨(x.1,fun _ => x.2 j + 1),rfl,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

def valueAt (s : KSub K K) (x : KVar K k) (h : Plan k) (n : Nat) : Val :=
  fun w => read k (env s n x) (h w)

def mono : Family Bool where
  rel f := f false ≤ f true
  base := Nat.le_refl _
  succ := fun h => Nat.succ_le_succ h

def three : Family (Option Bool) where
  rel f := f none = f (some false) ∨ f none = f (some true)
  base := .inl rfl
  succ := fun h => h.imp (congrArg Nat.succ) (congrArg Nat.succ)

theorem mono_zero {f : Bool → Dom k} (g : f false = zero k) : mono.lift k f := by
  induction k with
  | star => change Nat.le (f false) (f true); rw [g]; exact Nat.zero_le _
  | arr i j _ ih => exact fun ⦃a⦄ _ => ih (f := fun x => f x (a x)) (by rw [g]; rfl)

theorem three_zero {f : Option Bool → Dom k}
    (g : f none = zero k) (h : f (some false) = zero k) : three.lift k f := by
  induction k with
  | star => exact Or.inl (g.trans h.symm)
  | arr i j _ ih =>
    exact fun ⦃a⦄ _ => ih (f := fun x => f x (a x)) (by rw [g]; rfl) (by rw [h]; rfl)

variable {h : Plan k} (s : KSub K K) (v : KVar K k)

theorem grows (e : k.order ≤ 2) (l : h ∈ plans k 0) {n m} (u : n ≤ m) (w : State) :
    valueAt s v h n w ≤ valueAt s v h m w := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
  let ρ : Bool → Assignment K := fun b => if b then env s t else zeros K
  have p := mono.eval (iterate s n (.var v)) (ρ := ρ) (fun ⦃_⦄ _ => mono_zero rfl)
  have r := mono.apply p (plan_input mono e l (fun _ => w)
    (fun _ _ _ z => Nat.add_le_add_right z _) (fun _ _ => Nat.le_refl _))
  unfold valueAt env
  rw [compose]
  exact r

theorem frozen (e : k.order ≤ 2) (l : h ∈ plans k 0) {n m} (u : n ≤ m)
    (z : Varies (valueAt s v h n)) (w : State) : valueAt s v h m w = valueAt s v h n w := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨y,a,b⟩ := z w
  let ρ : Option Bool → Assignment K
    | some true => env s t
    | _ => zeros K
  let W : Option Bool → State
    | some false => y
    | _ => w
  have p := three.eval (iterate s n (.var v)) (ρ := ρ) (fun ⦃_⦄ _ => three_zero rfl rfl)
  have r := three.apply p (plan_input three e l W (by
    intro j _ f q
    rcases q with q|q
    · exact Or.inl (add_eq q (congrFun a j))
    · exact Or.inr (congrArg (fun x => x+w.1 j) q)) (fun _ _ => Or.inr rfl))
  unfold valueAt env
  rw [compose]
  exact (Or.resolve_left r b).symm

end TLCA12.Offset.Pattern.WalkRay.Response.Scale
