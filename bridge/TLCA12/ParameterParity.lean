import TLCA12.ParameterDistinct

/-! The right spine modulo two factors through a finite model at all
kinds. Its only use is to bound the possible delays of a fixed context. -/
namespace TLCA12.Offset.Pattern.Parameter.Parity
open FomegaCollapse Spine Scheme SpanTest
variable {K V : List Kind} {s t : KSub K K} {i j : Kind} {n d : Nat}

def Model : Kind → Type
  | .star => Fin 2
  | .arr i j => Model i → Model j

def base : (j : Kind) → Model j
  | .star => (0 : Fin 2)
  | .arr _ j => fun _ => base j

abbrev State (K : List Kind) := ∀ ⦃j⦄, KVar K j → Model j

def put (τ : State K) (b : Model i) : State (i :: K)
  | _, .top => b
  | _, .old x => τ x

def nilState (K : List Kind) : State K := fun ⦃i⦄ _ => base i

def parity (a : Nat) : Fin 2 := ⟨a % 2,Nat.mod_lt _ (by decide)⟩

def observe : {V : List Kind} → {k : Kind} → Con V k → State V → Model k
  | _, _, .var x, σ => σ x
  | _, _, .ap f a, σ => observe f σ (observe a σ)
  | _, _, .lam a, σ => fun b => observe a (put σ b)
  | _, _, .arr _ a, σ => parity ((observe a σ : Fin 2).val + 1)
  | _, _, .all j a, σ => observe a (put σ (base j))

def Link : (j : Kind) → Dom j → Model j → Prop
  | .star, a, b => parity a = b
  | .arr i j, f, g => ∀ a b, Link i a b → Link j (f a) (g b)

def Across (ρ : Assignment V) (σ : State V) :=
  ∀ ⦃j⦄ (x : KVar V j), Link j (ρ x) (σ x)

theorem base_link (j : Kind) : Link j (zero j) (base j) := by
  induction j with
  | star => rfl
  | arr i j _ ih => exact fun _ _ _ => ih

theorem under {ρ : Assignment V} {σ : State V} (h : Across ρ σ)
    {a : Dom i} {b : Model i} (p : Link i a b) : Across (bind ρ a) (put σ b) := by
  intro j x
  cases x with
  | top => exact p
  | old y => exact h y

theorem observe_link (a : Con V i) {ρ : Assignment V} {σ : State V} (h : Across ρ σ) :
    Link i (eval a ρ) (observe a σ) := by
  induction a with
  | var x => exact h x
  | ap f x u v => exact u h _ _ (v h)
  | lam a u => exact fun _ _ p => u (under h p)
  | arr _ a _ u =>
    have e : parity (eval a ρ) = observe a σ := u h
    rw [Link,eval,observe,← e]
    apply Fin.ext
    let k : Nat := eval a ρ
    change (k + 1) % 2 = (k % 2 + 1) % 2
    omega
  | all j _ u => exact u (under h (base_link j))

def step (s : KSub K K) (σ : State K) : State K := fun ⦃_⦄ x => observe (s x) σ

def orbit (s : KSub K K) : Nat → State K → State K
  | 0, σ => σ
  | n+1, σ => orbit s n (step s σ)

theorem orbit_link (s : KSub K K) (n : Nat) {ρ : Assignment K} {σ : State K}
    (h : Across ρ σ) : Across (run s n ρ) (orbit s n σ) := by
  induction n generalizing ρ σ with
  | zero => exact h
  | succ n ih => exact ih (fun ⦃_⦄ x => observe_link (s x) h)

theorem reads (s : KSub K K) (n : Nat) (a : Ty K) :
    parity (value (iterate s n a)) = observe a (orbit s n (nilState K)) := by
  rw [value,eval_iterate]
  exact observe_link a (orbit_link s n (fun ⦃_⦄ _ => base_link _))

end TLCA12.Offset.Pattern.Parameter.Parity
