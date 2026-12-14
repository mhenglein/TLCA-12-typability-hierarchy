import TLCA12.WalkCertOne

/-! Relations on an arbitrary family of evaluations. In particular
one can read off the possible first-order functions by taking as index
set all tuples of ground inputs. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response.Scale
open FomegaCollapse Spine
variable {K : List Kind} {i j k : Kind} {I : Type}

structure Family (I : Type) where
  rel : (I → Nat) → Prop
  base : rel (fun _ => 0)
  succ : ∀ {a}, rel a → rel (fun x => a x + 1)

def Family.lift (R : Family I) : (k : Kind) → (I → Dom k) → Prop
  | .star,f => R.rel f
  | .arr i j,f => ∀ ⦃a⦄, R.lift i a → R.lift j (fun x => f x (a x))

theorem Family.nil (R : Family I) (k : Kind) : R.lift k (fun _ => zero k) := by
  induction k with
  | star => exact R.base
  | arr _ _ _ ih => exact fun ⦃_⦄ _ => ih

def Family.matches (R : Family I) (ρ : I → Assignment K) :=
  ∀ ⦃k⦄ (v : KVar K k), R.lift k (fun x => ρ x v)

theorem Family.bind (R : Family I) {ρ : I → Assignment K} {a : I → Dom k}
    (h : R.matches ρ) (u : R.lift k a) :
    R.matches (fun x => Spine.bind (ρ x) (a x)) := by
  intro j v
  cases v with
  | top => exact u
  | old v => exact h v

theorem Family.eval (R : Family I) (A : Con K k) {ρ : I → Assignment K}
    (h : R.matches ρ) : R.lift k (fun x => Spine.eval A (ρ x)) := by
  induction A with
  | var v => exact h v
  | ap _ _ ih jh => exact ih h (jh h)
  | lam _ ih => exact fun ⦃_⦄ u => ih (R.bind h u)
  | arr _ _ _ ih => exact R.succ (ih h)
  | all i _ ih => exact ih (R.bind h (R.nil i))

def Good (k : Kind) (f : Dom k) := ∀ {I : Type} (R : Family I), R.lift k (fun _ => f)

theorem good_eval (A : Con K k) {ρ : Assignment K}
    (h : ∀ ⦃i⦄ (x : KVar K i), Good i (ρ x)) : Good k (eval A ρ) :=
  fun R => R.eval A (ρ := fun _ => ρ) (fun ⦃_⦄ x => h x R)

theorem good_zero (k : Kind) : Good k (zero k) := fun R => R.nil k

theorem good_env (s : KSub K K) (n : Nat) (x : KVar K k) : Good k (env s n x) :=
  good_eval _ (ρ := zeros K) (fun ⦃i⦄ _ => good_zero i)

def Family.inputs (R : Family I) : (k : Kind) → (I → Args k) → Prop
  | .star,_ => True
  | .arr i j,a => R.lift i (fun x => (a x).1) ∧ R.inputs j (fun x => (a x).2)

theorem Family.apply (R : Family I) {f : I → Dom k} {a : I → Args k}
    (h : R.lift k f) (p : R.inputs k a) :
    R.rel (fun x => read k (f x) (a x)) := by
  induction k with
  | star => exact h
  | arr i j _ ih => exact ih (h p.1) p.2

theorem Family.intro (R : Family I) {f : I → Dom k}
    (p : ∀ a, R.inputs k a → R.rel (fun x => read k (f x) (a x))) :
    R.lift k f := by
  induction k with
  | star => exact p (fun _ => ()) trivial
  | arr i j _ ih =>
    exact fun ⦃a⦄ h => ih (fun b u => p (fun x => (a x,b x)) ⟨h,u⟩)

/-- Selectors are exactly the available ground argument positions. -/
def slots : (k : Kind) → List (Args k → Nat)
  | .star => []
  | .arr .star j => (fun a => a.1) :: (slots j).map (fun u a => u a.2)
  | .arr (.arr _ _) _ => []

theorem columns (R : Family I) (e : k.order ≤ 1) (a : I → Args k) :
    R.inputs k a ↔ ∀ u ∈ slots k, R.rel (fun x => u (a x)) := by
  induction k with
  | star => simp [Family.inputs,slots]
  | arr i j _ ih =>
    obtain ⟨rfl,v⟩ := ground e
    constructor
    · rintro ⟨h,p⟩ u hu
      rw [slots] at hu
      rcases List.mem_cons.mp hu with rfl | t
      · exact h
      obtain ⟨w,l,rfl⟩ := List.mem_map.mp t
      exact (ih v _).mp p w l
    · intro h
      rw [slots] at h
      exact ⟨h _ List.mem_cons_self,(ih v _).mpr fun w l =>
        h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem l))⟩

def constant (k : Kind) (z : Nat) : Dom k :=
  match k with
  | .star => z
  | .arr _ j => fun _ => constant j z

def curry : (k : Kind) → (Args k → Nat) → Dom k
  | .star,f => f ()
  | .arr _ j,f => fun x => curry j (fun a => f (x,a))

theorem read_curry (f : Args k → Nat) (a : Args k) : read k (curry k f) a = f a := by
  induction k with
  | star => rfl
  | arr i j _ ih => exact ih (fun b => f (a.1,b)) a.2

theorem read_constant (z : Nat) (a : Args k) : read k (constant k z) a = z := by
  induction k with
  | star => rfl
  | arr _ _ _ ih => exact ih a.2

def Profile (k : Kind) (f : Args k → Nat) :=
  (∃ d, ∀ a, f a = d) ∨ ∃ u ∈ slots k, ∃ d, ∀ a, f a = u a + d

theorem shape {f : Dom k} (e : k.order ≤ 1) (h : Good k f) :
    Profile k (read k f) := by
  let R : Family (Args k) := ⟨Profile k,.inl ⟨0,fun _ => rfl⟩,by
    rintro a (⟨d,g⟩ | ⟨u,l,d,g⟩)
    · exact .inl ⟨d+1,fun x => congrArg Nat.succ (g x)⟩
    · exact .inr ⟨u,l,d+1,fun x => congrArg Nat.succ (g x)⟩⟩
  apply R.apply (h R) (a := id)
  exact (columns R e _).mpr (fun u l => .inr ⟨u,l,0,fun _ => rfl⟩)

end TLCA12.Offset.Pattern.WalkRay.Response.Scale
