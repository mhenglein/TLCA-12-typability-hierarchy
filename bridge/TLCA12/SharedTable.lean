import TLCA12.Cost

/-!
A table stores syntax, environments and derivations together. The indices
of Entry describe the unfolded data, not the payload of an instruction.
Every edge in an instruction points strictly backwards. Multiple edges
may use the same older entry, and unused entries are allowed.
-/
namespace TLCA12.Shared
open FomegaCollapse Cost Spine

inductive Entry where
  | kind (j : Kind)
  | scope (V : List Kind)
  | con {V : List Kind} {j : Kind} (a : Con V j)
  | ctx {V : List Kind} (Γ : OCtx V)
  | raw (t : Tm)
  | goal {V : List Kind} (Γ : OCtx V) (t : Tm) (A : Con V .star)

/-- Extra references beyond the three conclusion fields.
No entry is required for the conversion certificate. -/
inductive Rule (r : Nat) : List Entry → {V : List Kind} → OCtx V → Tm → Con V .star → Prop where
  | var {V} {Γ : OCtx V} {i A} : Γ[i]? = some A → A.Fits r → Rule r [] Γ (.var i) A
  | ap {V} {Γ : OCtx V} {f x A B} : Rule r [.goal Γ f (.arr A B), .goal Γ x A, .con A] Γ (.ap f x) B
  | lam {V} {Γ : OCtx V} {A B t} : A.Fits r → Rule r [.goal (A::Γ) t B] Γ (.lam t) (.arr A B)
  | gen {V} {Γ : OCtx V} {j t} {a : Con (j::V) .star} : j.order ≤ r →
      Rule r [.goal (Γ.wk j) t a,.kind j] Γ t (.all j a)
  | inst {V} {Γ : OCtx V} {j t} {a : Con (j::V) .star} (b : Con V j) : b.Fits r →
      Rule r [.goal Γ t (.all j a),.con b] Γ t (a.openAt b)
  | conv {V} {Γ : OCtx V} {t A B} : A.Conv B → B.Fits r → Rule r [.goal Γ t A] Γ t B

inductive Make (r : Nat) : List Entry → Entry → Prop where
  | star : Make r [] (.kind .star)
  | fn {j k} : Make r [.kind j,.kind k] (.kind (.arr j k))
  | empty : Make r [] (.scope [])
  | bind {j V} : Make r [.kind j,.scope V] (.scope (j::V))
  | atom {V j} (a : KVar V j) : Make r [.scope V] (.con (.var a))
  | call {V j k} {a : Con V (.arr j k)} {b : Con V j} : Make r [.con a,.con b] (.con (.ap a b))
  | abs {V j k} {a : Con (j::V) k} : Make r [.kind j,.con a] (.con (.lam a))
  | arrow {V} {A B : Con V .star} : Make r [.con A,.con B] (.con (.arr A B))
  | all {V j} {a : Con (j::V) .star} : Make r [.kind j,.con a] (.con (.all j a))
  | base {V} : Make r [.scope V] (.ctx (V := V) [])
  | cons {V} {Γ : OCtx V} {A} : Make r [.con A,.ctx Γ] (.ctx (A::Γ))
  | var (i : Nat) : Make r [] (.raw (.var i))
  | ap {f x} : Make r [.raw f,.raw x] (.raw (.ap f x))
  | lam {t} : Make r [.raw t] (.raw (.lam t))
  | infer {V} {Γ : OCtx V} {deps t A} : Rule r deps Γ t A →
      Make r (.ctx Γ :: .raw t :: .con A :: deps) (.goal Γ t A)

/-- The head is the most recent allocation. -/
inductive Table (r : Nat) : List Entry → Prop where
  | nil : Table r []
  | add {L deps z} : Table r L → Make r deps z → (∀ e ∈ deps, e ∈ L) → Table r (z::L)

variable {r i n : Nat} {V : List Kind} {j k : Kind} {Γ : OCtx V}
  {A B : Con V .star} {f x t : Tm} {L M deps : List Entry} {z : Entry}

def ProofAt (r : Nat) (Γ : OCtx V) (t : Tm) (A : Con V .star) (n : Nat) :=
  ∃ L, Table r L ∧ L.length = n ∧ Entry.goal Γ t A ∈ L

def depth : Tm → Nat
  | .var _ => 1
  | .ap a b => max (depth a) (depth b) + 1
  | .lam a => depth a + 1

def Bound (r n : Nat) : Entry → Prop
  | .kind i => kindCost i ≤ n
  | .con a => height a ≤ n
  | .goal g m a => Proof r n n g m a
  | _ => True

theorem Bound.next (h : Bound r n z) : Bound r (n+1) z := by
  cases z <;> simp only [Bound] at h ⊢
  · exact Nat.le_succ_of_le h
  · exact Nat.le_succ_of_le h
  · exact h.weaken (Nat.le_succ _) (Nat.le_succ _)

private theorem Rule.check (h : Rule r deps Γ t A) (ok : ∀ e ∈ deps, Bound r n e) :
    Proof r (n+1) (n+1) Γ t A := by
  cases h <;> simp [Bound] at ok
  case var => exact .var (by assumption) (by assumption)
  case ap =>
    exact (Proof.ap ok.1 ok.2.1 ok.2.2).weaken (Nat.le_succ _) (Nat.le_succ _)
  case lam => exact (Proof.lam ok (by assumption)).weaken (Nat.le_succ _) (Nat.le_succ _)
  case gen => exact (Proof.gen ok.1 (by assumption) ok.2).weaken (Nat.le_succ _) (Nat.le_refl _)
  case inst => exact (Proof.inst _ ok.1 (by assumption) ok.2).weaken (Nat.le_succ _) (Nat.le_refl _)
  case conv => exact (Proof.conv ok (by assumption) (by assumption)).weaken (Nat.le_succ _) (Nat.le_succ _)

private theorem Make.check (op : Make r deps z) (ok : ∀ e ∈ deps, Bound r n e) :
    Bound r (n+1) z := by
  cases op with
  | infer h => exact h.check (fun e he => ok e (by simp [he]))
  | _ =>
    simp only [List.forall_mem_cons,Bound] at ok
    simp only [Bound,kindCost,height] <;> first | trivial | omega

theorem Table.bounds (h : Table r L) : ∀ e ∈ L, Bound r L.length e := by
  induction h with
  | nil => simp
  | add prev op refs ih =>
    intro e he
    rw [List.length_cons]
    rcases List.mem_cons.mp he with eq | old
    · subst e
      exact op.check (fun a h => ih a (refs a h))
    · exact (ih e old).next

theorem ProofAt.charged (h : ProofAt r Γ t A n) : Proof r n n Γ t A := by
  obtain ⟨L,ok,rfl,mem⟩ := h
  exact ok.bounds _ mem

end TLCA12.Shared
