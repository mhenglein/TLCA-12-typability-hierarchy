import TLCA12.SharedBuild

/-! Along a deepest branch every raw term node needs its own syntax
entry and its own proof entry. The two contributions are disjoint. -/
namespace TLCA12.Shared
open FomegaCollapse
variable {r a b n : Nat} {V : List Kind} {Γ : OCtx V} {A : Con V .star}
  {t : Tm} {deps L : List Entry} {z : Entry}

def Subject (a b : Nat) : Entry → Prop
  | .raw t => depth t ≤ a
  | .goal _ t _ => depth t ≤ b
  | _ => True

private theorem Subject.mono (h : Subject a b z) {c d : Nat} (ac : a ≤ c) (bd : b ≤ d) :
    Subject c d z := by
  cases z <;> simp only [Subject] at h ⊢ <;> omega

theorem Rule.subject (rule : Rule r deps Γ t A) (ok : ∀ e ∈ deps, Subject a b e) :
    depth t ≤ b+1 := by
  cases rule <;> simp [Subject] at ok <;> (try simp only [depth]) <;> omega

private theorem allocateOne (op : Make r deps z) (ok : ∀ e ∈ deps, Subject a b e) :
    ∃ c d, a ≤ c ∧ b ≤ d ∧ c+d = a+b+1 ∧ Subject c d z := by
  cases op with
  | infer rule =>
    exact ⟨a,b+1,Nat.le_refl _,Nat.le_succ _,by omega,
      rule.subject (a := a) (fun e he => ok e (by simp [he]))⟩
  | _ =>
    refine ⟨a+1,b,Nat.le_succ _,Nat.le_refl _,by omega,?_⟩
    simp only [List.forall_mem_cons,Subject] at ok
    simp only [Subject,depth] <;> first | trivial | omega

theorem Table.split (valid : Table r L) :
    ∃ a b, a+b = L.length ∧ ∀ e ∈ L, Subject a b e := by
  induction valid with
  | nil => exact ⟨0,0,rfl,by simp⟩
  | add _ op refs ih =>
    obtain ⟨a,b,e,bounds⟩ := ih
    obtain ⟨c,d,ac,bd,sum,top⟩ := allocateOne (a := a) (b := b) op
      (fun x hx => bounds x (refs x hx))
    refine ⟨c,d,by rw [sum,e,List.length_cons],?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact top
    · exact (bounds x old).mono ac bd

theorem ProofAt.twice (h : ProofAt r Γ t A n) : 2 * depth t ≤ n := by
  obtain ⟨L,ok,rfl,mem⟩ := h
  obtain ⟨a,b,eq,bound⟩ := ok.split
  have left : depth t ≤ a := bound _ (ok.fields mem).2.1
  have right : depth t ≤ b := bound _ mem
  omega

end TLCA12.Shared
