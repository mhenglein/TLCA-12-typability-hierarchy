import TLCA12.PatternNecessarySafe

/-! Logical relations for Peng's arrow spine interpretation. A proper
type is observed under all assignments. Universals bind semantic zero. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine
variable {K V : List Kind} {i j k : Kind}

abbrev View (K : List Kind) := Assignment K → Nat

structure Rule (K : List Kind) where
  P : View K → View K → Prop
  base : P (fun _ => 0) (fun _ => 0)
  step : ∀ {f g}, P f g → P (fun r => f r + 1) (fun r => g r + 1)

def blank (K : List Kind) : (j : Kind) → Con K j
  | .star => .all .star (.var .top)
  | .arr i j => .lam (blank (i :: K) j)

theorem blank_eval (ρ : Assignment K) (j : Kind) : eval (blank K j) ρ = zero j := by
  induction j generalizing K with
  | star => rfl
  | arr i j _ ih =>
    change (fun x => eval (blank (i :: K) j) (bind ρ x)) = _
    funext x
    exact ih _

def addArg (s : KSub V K) (a : Con K i) : KSub (i :: V) K
  | _, .top => a
  | _, .old x => s x

theorem plug (a : Con (i :: V) j) (s : KSub V K) (b : Con K i) :
    (a.sub (s.lift i)).openAt b = a.sub (addArg s b) := by
  rw [Con.openAt,Con.sub_sub]
  apply congrArg (fun u : KSub _ _ => a.sub u)
  funext k x
  cases x with
  | top => rfl
  | old x => exact Con.open_wk _ _

namespace Rule

def Tracks (R : Rule K) : (k : Kind) → Con K k → Con K k → Prop
  | .star, a, b => R.P (eval a) (eval b)
  | .arr i j, f, g => ∀ {a b : Con K i}, Tracks R i a b → Tracks R j (f.ap a) (g.ap b)

variable {R : Rule K}

theorem move {a b c d : Con K k} (h : R.Tracks k a b)
    (u : ∀ ρ, eval c ρ = eval a ρ) (v : ∀ ρ, eval d ρ = eval b ρ) :
    R.Tracks k c d := by
  induction k with
  | star =>
    rw [Tracks,funext u,funext v]
    exact h
  | arr i j _ ih =>
    intro x y p
    exact ih (h p) (fun ρ => congrFun (u ρ) _) (fun ρ => congrFun (v ρ) _)

theorem zeros {a b : Con K k} (u : ∀ ρ, eval a ρ = zero k)
    (v : ∀ ρ, eval b ρ = zero k) : R.Tracks k a b := by
  induction k with
  | star =>
    rw [Tracks,funext u,funext v]
    exact R.base
  | arr i j _ ih =>
    intro x y _
    exact ih (fun ρ => congrFun (u ρ) _) (fun ρ => congrFun (v ρ) _)

theorem under {s t : KSub V K}
    (h : ∀ ⦃k⦄ (x : KVar V k), R.Tracks k (s x) (t x))
    {a b : Con K i} (e : R.Tracks i a b) :
    ∀ ⦃k⦄ (x : KVar (i :: V) k), R.Tracks k (addArg s a x) (addArg t b x) := by
  intro k x
  cases x with
  | top => exact e
  | old y => exact h y

theorem fundamental (a : Con V k) {s t : KSub V K}
    (h : ∀ ⦃j⦄ (x : KVar V j), R.Tracks j (s x) (t x)) :
    R.Tracks k (a.sub s) (a.sub t) := by
  induction a with
  | var x => exact h x
  | ap f x i j => exact i h (j h)
  | arr a b _ ih => exact R.step (ih h)
  | @lam W i j a ih =>
    intro x y p
    apply move (ih (under h p))
    · intro ρ
      rw [Con.sub,eval_conv (.beta _ _),plug]
    · intro ρ
      rw [Con.sub,eval_conv (.beta _ _),plug]
  | @all W i a ih =>
    have e : R.Tracks i (blank K i) (blank K i) :=
      zeros (fun ρ => blank_eval ρ i) (fun ρ => blank_eval ρ i)
    apply move (ih (under h e))
    · intro ρ
      rw [Con.sub,eval,← blank_eval ρ i,← eval_open,plug]
    · intro ρ
      rw [Con.sub,eval,← blank_eval ρ i,← eval_open,plug]

end Rule

end TLCA12.Offset.Pattern.Parameter
