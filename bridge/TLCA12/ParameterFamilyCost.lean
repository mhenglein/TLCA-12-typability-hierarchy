import TLCA12.ParameterPolicies

/-! Vary actual values over all instances of one reference. A
second-order value has a separate budget for each fixed future
argument list, uniform in the actual instances and dictionary. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

structure Source (K : List Kind) (i : Kind) where
  ref : Con K i
  accepts : List (Ty K) → Con K i → Prop

variable {x : Source K i}

def Supply (s t : KSub K K) (M : Nat) (x : Source K i) :=
  ∀ ⦃j : Kind⦄, j.order ≤ 1 → ∀ q : Args K j i,
    ∃ E : List (Ty K), E.length ≤ M ∧
      ∀ ⦃D⦄, E ⊆ D → ∀ ⦃a⦄, x.accepts D a →
        ∀ ⦃p⦄, Args.Match s t D j p q → Ready s t D j (p.run a)

structure Sound (s t : KSub K K) (M : Nat) (x : Source K i) : Prop where
  link : ∀ ⦃D a⦄, x.accepts D a → Link s t D a x.ref
  use : (∀ ⦃D a⦄, x.accepts D a → eval a (zeros K) = zero i) ∨
    (i.order ≤ 2 ∧ Supply s t M x)

theorem Sound.raise (h : Sound s t M x) (l : M ≤ N) : Sound s t N x := by
  refine ⟨h.link,h.use.imp_right (fun u => ⟨u.1,?_⟩)⟩
  intro j a q
  obtain ⟨E,e,w⟩ := u.2 a q
  exact ⟨E,Nat.le_trans e l,w⟩

def Basic (s t : KSub K K) (x : Source K i) :=
  i.order ≤ 1 → ∀ ⦃D a⦄, x.accepts D a → Ready s t D i a

def plain (s t : KSub K K) (b : Con K i) : Source K i where
  ref := b
  accepts D a := Link s t D a b ∧ Ready s t D i a

theorem plain_sound (s t : KSub K K) (M : Nat) (b : Con K i) (l : i.order ≤ 2) :
    Sound s t M (plain s t b) := by
  refine ⟨fun ⦃_ _⦄ h => h.1,.inr ⟨l,?_⟩⟩
  intro j _ q
  refine ⟨[],Nat.zero_le _,?_⟩
  intro D _ a h p u
  exact u.ready h.2

theorem plain_basic (s t : KSub K K) (b : Con K i) : Basic s t (plain s t b) :=
  fun _ ⦃_ _⦄ h => h.2

def free (x : KVar K i) : Source K i where
  ref := .var x
  accepts _ a := a = .var x

theorem free_sound (s t : KSub K K) (M : Nat) (x : KVar K i) :
    Sound s t M (free x) := by
  constructor
  · intro D a h
    change a = .var x at h
    subst a
    exact (id_inputs s t D x).1
  · left
    intro D a h
    change a = .var x at h
    subst a
    rfl

end TLCA12.Offset.Pattern.Parameter.Third
