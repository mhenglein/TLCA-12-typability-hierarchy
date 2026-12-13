import TLCA12.SharedTable

/-! Finite tables can be concatenated. Consequently any finite list of
individually available entries can be provided simultaneously. -/
namespace TLCA12.Shared
open FomegaCollapse Cost

variable {r i n : Nat} {V : List Kind} {j : Kind} {Γ : OCtx V}
  {A B : Con V .star} {t : Tm} {L M deps : List Entry} {z : Entry}

theorem Table.append (a : Table r L) (b : Table r M) : Table r (L ++ M) := by
  induction a with
  | nil => exact b
  | add _ op refs ih =>
    exact .add ih op (fun e h => List.mem_append_left _ (refs e h))

theorem Table.fields (ok : Table r L) (mem : Entry.goal Γ t A ∈ L) :
    Entry.ctx Γ ∈ L ∧ Entry.raw t ∈ L ∧ Entry.con A ∈ L := by
  induction ok with
  | nil => contradiction
  | add _ op refs ih =>
    rcases List.mem_cons.mp mem with eq | old
    · subst_vars
      cases op with
      | infer =>
        exact ⟨List.mem_cons_of_mem _ (refs _ (by simp)),
          List.mem_cons_of_mem _ (refs _ (by simp)),List.mem_cons_of_mem _ (refs _ (by simp))⟩
    · exact ⟨List.mem_cons_of_mem _ (ih old).1,List.mem_cons_of_mem _ (ih old).2.1,
        List.mem_cons_of_mem _ (ih old).2.2⟩

def Available (r : Nat) (z : Entry) := ∃ L, Table r L ∧ z ∈ L

theorem collect (h : ∀ z ∈ deps, Available r z) :
    ∃ L, Table r L ∧ ∀ z ∈ deps, z ∈ L := by
  induction deps with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons z rest ih =>
    obtain ⟨L,a,p⟩ := h z List.mem_cons_self
    obtain ⟨M,b,q⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    refine ⟨L ++ M,a.append b,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | he
    · exact List.mem_append_left _ p
    · exact List.mem_append_right _ (q _ he)

theorem allocate (op : Make r deps z) (h : ∀ x ∈ deps, Available r x) :
    Available r z := by
  obtain ⟨L,a,p⟩ := collect h
  exact ⟨_,a.add op p,List.mem_cons_self⟩

theorem kinds (j : Kind) : Available r (.kind j) := by
  induction j with
  | star => exact allocate .star (by simp)
  | arr _ _ ih jh => exact allocate .fn (by simp [ih,jh])

theorem scopes (V : List Kind) : Available r (.scope V) := by
  induction V with
  | nil => exact allocate .empty (by simp)
  | cons _ _ ih => exact allocate .bind (by simp [kinds,ih])

theorem expr (a : Con V j) : Available r (.con a) := by
  induction a with
  | var x => exact allocate (.atom x) (by simp [scopes])
  | ap _ _ ih jh => exact allocate .call (by simp [ih,jh])
  | lam _ ih => exact allocate .abs (by simp [kinds,ih])
  | arr _ _ ih jh => exact allocate .arrow (by simp [ih,jh])
  | all _ _ ih => exact allocate .all (by simp [kinds,ih])

theorem contexts (Γ : OCtx V) : Available r (.ctx Γ) := by
  induction Γ with
  | nil => exact allocate .base (by simp [scopes])
  | cons _ _ ih => exact allocate .cons (by simp [expr,ih])

theorem terms (t : Tm) : Available r (.raw t) := by
  induction t with
  | var i => exact allocate (.var i) (by simp)
  | ap _ _ ih jh => exact allocate .ap (by simp [ih,jh])
  | lam _ ih => exact allocate .lam (by simp [ih])

theorem build (h : Ranked r Γ t A) : Available r (.goal Γ t A) := by
  induction h with
  | var e fit => exact allocate (.infer (.var e fit)) (by simp [contexts,terms,expr])
  | @ap _ _ _ _ a _ _ _ ih jh => exact allocate (.infer (.ap (A := a))) (by simp [contexts,terms,expr,ih,jh])
  | lam _ fit ih => exact allocate (.infer (.lam fit)) (by simp [contexts,terms,expr,ih])
  | gen _ fit ih => exact allocate (.infer (.gen fit)) (by simp [contexts,terms,expr,kinds,ih])
  | @inst _ _ _ _ a b _ fit ih =>
    exact allocate (.infer (.inst (a := a) b fit)) (by simp [contexts,terms,expr,ih])
  | conv _ e fit ih =>
    exact allocate (.infer (.conv e fit)) (by simp [contexts,terms,expr,ih])

theorem adequate : Ranked r Γ t A ↔ ∃ n, ProofAt r Γ t A n := by
  constructor
  · intro h
    obtain ⟨L,ok,mem⟩ := build h
    exact ⟨L.length,L,ok,rfl,mem⟩
  · rintro ⟨n,p⟩
    exact p.charged.ranked

end TLCA12.Shared
