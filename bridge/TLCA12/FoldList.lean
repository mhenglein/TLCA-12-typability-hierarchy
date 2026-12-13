import TLCA12.FoldLet

/-! Bind any finite list of terms which see the original context
only. The body sees the new variables in the order of the list. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {K : List Kind} {r : Nat} {Γ Δ : OCtx K} {A : Con K .star}
  {m : Tm} {ms : List Tm}

inductive Fields (r : Nat) (Γ : OCtx K) : List Tm → OCtx K → Prop
  | nil : Fields r Γ [] []
  | cons {m ms T ps} : Ranked r Γ m T → Fields r Γ ms ps →
      Fields r Γ (m :: ms) (T :: ps)

theorem Fields.length (h : Fields r Γ ms Δ) : ms.length = Δ.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Fields.fits (h : Fields r Γ ms Δ) : ∀ T ∈ Δ, T.Fits r := by
  induction h with
  | nil => simp
  | cons first _ ih => exact List.forall_mem_cons.mpr ⟨first.fits,ih⟩

theorem Fields.read (h : Fields r Γ ms Δ) {i : Nat} (term : ms[i]? = some m)
    (ty : Δ[i]? = some A) : Ranked r Γ m A := by
  induction h generalizing i with
  | nil => simp at term
  | cons first _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at term ty
      subst m
      subst A
      exact first
    | succ i => exact ih term ty

theorem Fields.of_get (size : ms.length = Δ.length)
    (h : ∀ (i : Nat) (t : Tm) (P : Con K .star), ms[i]? = some t → Δ[i]? = some P → Ranked r Γ t P) :
    Fields r Γ ms Δ := by
  induction ms generalizing Δ with
  | nil =>
    have eq : Δ = [] := List.eq_nil_of_length_eq_zero size.symm
    exact eq.symm ▸ Fields.nil
  | cons x xs ih =>
    cases Δ with
    | nil => simp at size
    | cons T ps =>
      exact .cons (h 0 x T rfl rfl)
        (ih (by simpa using size) (fun i t P ht hP => h (i+1) t P ht hP))

def lets : List Tm → Tm → Tm
  | [], body => body
  | x :: xs, body => lets xs (.ap (.lam body) (x.ren (fun i => xs.length + i)))

theorem shift (Δ : OCtx K) (i : Nat) :
    (Δ ++ Γ)[Δ.length + i]? = Γ[i]? := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem lets_iff :
    Ranked r Γ (lets ms m) A ↔
      ∃ ps, Fields r Γ ms ps ∧ Ranked r (ps ++ Γ) m A := by
  induction ms generalizing m with
  | nil =>
    refine ⟨fun h => ⟨[],.nil,h⟩,?_⟩
    rintro ⟨ps,p,h⟩
    cases p
    exact h
  | cons x xs ih =>
    rw [lets,ih]
    constructor
    · rintro ⟨ps,f,h⟩
      obtain ⟨T,first,body⟩ := split h
      refine ⟨T :: ps,.cons ?_ f,body⟩
      apply Ranked.unrename (fun i => xs.length + i) first
      intro i U hi
      rwa [f.length,shift] at hi
    · rintro ⟨ps,f,h⟩
      cases f with
      | @cons _ _ T ts first tail =>
        refine ⟨ts,tail,.ap (.lam h first.fits) (first.rename _ ?_)⟩
        intro i U hi
        rw [tail.length,shift]
        exact hi

end TLCA12.Offset.Fold
