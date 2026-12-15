import TLCA12.ParameterForest

/-! Compare each instance with the same reference substitution,
at every stage of both actions. Only the instance needs a readiness
proof. A variable still observed as zero can be charged at its use. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {u v : KSub V K}

def Inputs (s t : KSub K K) (D : List (Ty K)) (u v : KSub V K) :=
  ∀ ⦃i⦄ (x : KVar V i), Link s t D (u x) (v x) ∧
    (eval (u x) (zeros K) = zero i ∨ Ready s t D i (u x))

theorem Inputs.extend (h : Inputs s t D u v) {a b : Con K i}
    (g : Link s t D a b) (r : Ready s t D i a) :
    Inputs s t D (addArg u a) (addArg v b) := by
  intro j x
  cases x with
  | top => exact ⟨g,.inr r⟩
  | old x => exact h x

theorem iter_sub (a : Con V i) (u : KSub V K) (s : KSub K K) (n : Nat) :
    iterate s n (a.sub u) = a.sub (fun ⦃_⦄ x => iterate s n (u x)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ,ih,Con.sub_sub];rfl

theorem walk_sub (a : Con V i) (u : KSub V K) (s t : KSub K K) (p q : Nat) :
    walk s t (a.sub u) p q = a.sub (fun ⦃_⦄ x => walk s t (u x) p q) := by
  rw [walk,iter_sub,iter_sub];rfl

theorem Inputs.link (h : Inputs s t D u v) (a : Con V i) :
    Link s t D (a.sub u) (a.sub v) := by
  intro p q
  rw [walk_sub,walk_sub]
  exact Rule.fundamental a (fun ⦃_⦄ x => (h x).1 p q)

theorem test_refl (R : Rule K) (a : Con K i)
    (v : ∀ ⦃k⦄ (x : KVar K k), R.Tracks k (.var x) (.var x)) :
    R.Tracks i a a := by
  have w := Rule.fundamental (R := R) a
    (s := KSub.identity) (t := KSub.identity) v
  simpa only [Con.sub_id] using w

theorem zero_link (s t : KSub K K) (D : List (Ty K)) (p q : Nat) {a b : Con K k}
    (v : eval a (zeros K) = zero k) (w : eval b (zeros K) = zero k) :
    (testAt s t D p q).Tracks k a b := by
  induction k with
  | star => exact Or.inl (v.trans w.symm)
  | arr i j _ ih =>
    intro x y _
    exact ih (congrFun v _) (congrFun w _)

theorem id_inputs (s t : KSub K K) (D : List (Ty K)) :
    Inputs s t D KSub.identity KSub.identity := by
  intro i x
  refine ⟨?_,.inl rfl⟩
  intro p q
  exact test_refl _ _ (fun ⦃_⦄ _ => zero_link _ _ _ _ _ rfl rfl)

end TLCA12.Offset.Pattern.Parameter.Raw
