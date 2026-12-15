import TLCA12.ParameterArithmetic

/-! Passing an order-two operand multiplies the budget. Any
smaller operand is charged only once, then pushed ready. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

variable {X : Sources V K} {q : Calls K j i}

variable {g : Con V (.arr k i)} {a : Con V k}

theorem CoversCost.ap (fg : CoversCost s t g) (fa : CoversCost s t a)
    (l : k.order ≤ 2) : CoversCost s t (g.ap a) := by
  intro j M m X v q b z
  rw [weight]
  split
  · rw [Nat.mul_add]
    exact Funds.low v
      (fg m v (.push (plain s t (a.sub (refs X))) q)
        ⟨plain_sound _ _ _ _ l,plain_basic _ _ _,b⟩ z)
      (fa m v .nil trivial (by assumption))
  · rename_i hi
    have y : M ≤ M * weight a := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (positive a)
    have o : Basic s t (instances X a) := fun e => (hi e).elim
    have c := fg (Nat.le_trans m y) (v.raise y) (.push (instances X a) q)
      ⟨fa.supply l m v,o,b.raise y⟩ z
    rw [Nat.mul_comm (weight g),← Nat.mul_assoc]
    exact Funds.high c

theorem cover (h : Commute s t) (a : Con V i) (ok : a.Fits 3) : CoversCost s t a := by
  induction a with
  | var x =>
    intro j M m X v q b l
    rw [weight,Nat.mul_one]
    exact .var h m x l v b
  | all i a =>
    intro j M m X v q b l
    cases q
    rw [weight,Nat.mul_one]
    exact .all h m a v
  | arr a b p z =>
    intro j M m X v q _ _
    cases q
    rw [weight,Nat.mul_add]
    exact .arr (p ok.1 m v .nil trivial (Nat.zero_le _)) (z ok.2 m v .nil trivial (Nat.zero_le _))
  | ap g a p z =>
    exact .ap (p ok.1) (z ok.2) (Nat.le_of_succ_le_succ (Nat.max_le.mp ok.1.order).1)
  | @lam V i k a p =>
    intro j M m X v q w l
    rw [weight]
    cases q with
    | nil =>
      have d : i.order = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_succ_le_succ (Nat.max_le.mp l).1)
      obtain rfl := Arity.ground d
      exact .lam (p ok.2 m (v.extend (plain_sound _ _ _ _ (Nat.zero_le _))) .nil trivial
        (Nat.max_le.mp l).2)
    | push x q => exact .pop (p ok.2 m (v.extend w.1) q w.2.2 l)

theorem dictionary (h : Commute s t) {A : Ty K} (ok : A.Fits 3) :
    ∃ D, D.length ≤ weight A ∧ Forest s t D A := by
  let X : Sources K K := fun ⦃_⦄ x => free x
  have good : Fits s t 1 X := fun ⦃_⦄ x => free_sound _ _ _ x
  obtain ⟨E,v,w⟩ := cover h A ok (Nat.le_refl _) good .nil trivial (Nat.zero_le _)
  have u : Accepts X E KSub.identity := fun ⦃_⦄ _ => rfl
  have y := w (D := E) (fun _ e => e) u .nil
  rw [Args.run,Con.sub_id] at y
  rw [Nat.one_mul] at v
  exact ⟨E,v,y⟩

end TLCA12.Offset.Pattern.Parameter.Third
