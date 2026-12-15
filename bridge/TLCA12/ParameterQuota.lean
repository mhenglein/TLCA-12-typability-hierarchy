import TLCA12.ParameterStack

/-! One reference for a variable occurrence or a universal, none
for arrow and application nodes. Bound variables are counted too. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

/-- Stop at universals, since only arrows can be traversed. -/
def leaves : {V : List Kind} → {i : Kind} → Con V i → Nat
  | _, _, .var _ => 1
  | _, _, .all _ _ => 1
  | _, _, .arr a b => leaves a + leaves b
  | _, _, .ap a b => leaves a + leaves b
  | _, _, .lam a => leaves a

theorem leaves_cost (a : Con V i) : leaves a ≤ size a := by
  induction a <;> simp only [leaves,size] <;> omega

def Quota (s t : KSub K K) (a : Con V i) (v : KSub V K) (q : Args K j i) :=
  ∃ E : List (Ty K), E.length ≤ leaves a ∧
    ∀ ⦃D : List (Ty K)⦄, E ⊆ D → ∀ ⦃u : KSub V K⦄, Inputs s t D u v →
      ∀ ⦃p : Args K j i⦄, Args.Match s t D j p q → Ready s t D j (p.run (a.sub u))

variable {v : KSub V K} {q : Args K j i}

theorem Quota.var (h : Commute s t) (x : KVar V i) (l : j.order ≤ 1) :
    Quota s t (.var x) v q := by
  refine ⟨[sample (q.run (v x))],Nat.le_refl _,?_⟩
  intro D sub u e p m
  obtain ⟨w,z|r⟩ := e x
  · exact read_neutral h l (p.zero z) (m.link w) (sub List.mem_cons_self)
  · exact m.ready r

theorem Quota.all (h : Commute s t) (a : Ty (i :: V)) :
    Quota s t (.all i a) v (.nil : Args K .star .star) := by
  refine ⟨[(Con.all i a).sub v],Nat.le_refl _,?_⟩
  intro D sub u e p m
  cases m
  exact known_all ((e.link (.all i a)).known h (sub List.mem_cons_self))

theorem Quota.arr {a b : Ty V}
    (x : Quota s t a v (.nil : Args K .star .star))
    (y : Quota s t b v (.nil : Args K .star .star)) :
    Quota s t (.arr a b) v (.nil : Args K .star .star) := by
  obtain ⟨E,l,g⟩ := x
  obtain ⟨F,r,w⟩ := y
  refine ⟨E++F,?_,?_⟩
  · rw [List.length_append,leaves]; exact Nat.add_le_add l r
  · intro D sub u e p m
    cases m
    exact Forest.arr (g (fun _ z => sub (List.mem_append_left _ z)) e .nil)
      (w (fun _ z => sub (List.mem_append_right _ z)) e .nil)

theorem Quota.ap {a : Con V k} {f : Con V (.arr k i)}
    (x : Quota s t f v (.push (a.sub v) q))
    (y : Quota s t a v (.nil : Args K k k)) :
    Quota s t (f.ap a) v q := by
  obtain ⟨E,l,g⟩ := x
  obtain ⟨F,r,w⟩ := y
  refine ⟨E++F,?_,?_⟩
  · rw [List.length_append,leaves]; exact Nat.add_le_add l r
  · intro D sub u e p m
    have z := w (fun _ z => sub (List.mem_append_right _ z)) e .nil
    exact g (fun _ z => sub (List.mem_append_left _ z)) e (.push (e.link a) z m)

end TLCA12.Offset.Pattern.Parameter.Raw
