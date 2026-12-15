import TLCA12.ParameterReference

/-! A first-order constructor must work on arbitrary covered
proper arguments. A neutral head needs just one reference. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {A B : Ty K}

def Forest (s t : KSub K K) (D : List (Ty K)) (A : Ty K) :=
  ∀ ⦃B d⦄, Below B d (nf A) → Known s t D B

theorem Forest.root (h : Forest s t D A) : Known s t D A :=
  (h .here).conv (conv_nf _).symm

theorem Forest.arr (u : Forest s t D A) (v : Forest s t D B) :
    Forest s t D (.arr A B) := by
  intro X d e
  rw [nf_arr] at e
  cases e with
  | here => exact (v .here).arr _
  | left p => exact u p
  | right p => exact v p

theorem single (u : Known s t D A) (o : ∀ B C, nf A ≠ .arr B C) :
    Forest s t D A := by
  intro X d e
  generalize q : nf A = T at e
  cases e with
  | here => exact u.conv ((conv_nf _).trans (q ▸ Con.Conv.refl _))
  | left => exact (o _ _ q).elim
  | right => exact (o _ _ q).elim

theorem known_zero (u : Known s t D A) (z : eval A (zeros K) = zero .star) :
    Forest s t D A := by
  apply single u
  intro B C e
  have a := value_conv (conv_nf A)
  rw [e] at a
  change value A = value C + 1 at a
  change value A = 0 at z
  omega

theorem known_all {a : Ty (i :: K)} (u : Known s t D (.all i a)) :
    Forest s t D (.all i a) := by
  apply single u
  intro B C
  rw [nf_all]
  intro z
  cases z

def Ready (s t : KSub K K) (D : List (Ty K)) : (i : Kind) → Con K i → Prop
  | .star, a => Forest s t D a
  | .arr i j, f => ∀ a : Con K i, Ready s t D i a → Ready s t D j (f.ap a)

theorem Ready.conv {a b : Con K i} (h : Ready s t D i a) (e : a.Conv b) :
    Ready s t D i b := by
  induction i with
  | star =>
    rw [Ready,Forest,← nf_eq e]
    exact h
  | arr i j _ ih =>
    intro x u
    exact ih (h x u) (.ap e (.refl _))

def sample : {i : Kind} → Con K i → Ty K
  | .star, a => a
  | .arr i _, f => sample (f.ap (blank K i))

theorem read_neutral (h : Commute s t) {a b : Con K i} (lo : i.order ≤ 1)
    (z : eval a (zeros K) = zero i) (e : Link s t D a b) (v : sample b ∈ D) :
    Ready s t D i a := by
  induction i with
  | star => exact known_zero (e.known h v) z
  | arr i j _ ih =>
    have gi : i = .star := by
      cases i with
      | star => rfl
      | arr => simp only [Kind.order] at lo;omega
    subst i
    intro x u
    have f : Forest s t D x := u
    exact ih (Nat.max_le.mp lo).2 (congrFun z _) (e.ap (f.root.link _)) v

end TLCA12.Offset.Pattern.Parameter.Raw
