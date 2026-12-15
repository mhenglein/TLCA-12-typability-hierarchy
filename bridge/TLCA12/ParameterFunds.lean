import TLCA12.ParameterDemand

/-! Evaluate a raw constructor against all families of a given budget.
Output entries are chosen before fixing any actual arguments. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

variable {X : Sources V K} {q : Calls K j i}

def Funds (s t : KSub K K) (a : Con V i) (N : Nat) (X : Sources V K) (q : Calls K j i) :=
  ∃ E : List (Ty K), E.length ≤ N ∧
    ∀ ⦃D : List (Ty K)⦄, E ⊆ D → ∀ ⦃u : KSub V K⦄, Accepts X D u →
      ∀ ⦃p : Args K j i⦄, Calls.Match D j p q → Ready s t D j (p.run (a.sub u))

theorem Funds.raise {a : Con V i} (h : Funds s t a M X q) (l : M ≤ N) :
    Funds s t a N X q := by
  obtain ⟨E,e,u⟩ := h
  exact ⟨E,Nat.le_trans e l,u⟩

theorem Funds.var (h : Commute s t) (m : 1 ≤ M) (x : KVar V i) (l : j.order ≤ 1)
    (b : Fits s t M X) (v : Calls.Valid s t M q) : Funds s t (.var x) M X q := by
  rcases (b x).use with z|⟨a,g⟩
  · refine ⟨[sample (q.args.run (X x).ref)],m,?_⟩
    intro D e u r p w
    exact read_neutral h l (p.zero (z (r x)))
      (w.link v ((b x).link (r x))) (e List.mem_cons_self)
  · obtain ⟨E,d,w⟩ := g l q.args
    refine ⟨E,d,?_⟩
    intro D e u r p c
    exact w e (r x) (c.ready v a)

theorem Funds.all (h : Commute s t) (m : 1 ≤ M) (a : Ty (i :: V))
    (b : Fits s t M X) : Funds s t (.all i a) M X (.nil : Calls K .star .star) := by
  refine ⟨[(Con.all i a).sub (refs X)],m,?_⟩
  intro D e u r p w
  cases w
  exact known_all ((b.link r (.all i a)).known h (e List.mem_cons_self))

theorem Funds.arr {a b : Ty V}
    (x : Funds s t a M X (.nil : Calls K .star .star))
    (y : Funds s t b N X (.nil : Calls K .star .star)) :
    Funds s t (.arr a b) (M+N) X (.nil : Calls K .star .star) := by
  obtain ⟨E,l,g⟩ := x
  obtain ⟨F,r,w⟩ := y
  refine ⟨E++F,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add l r
  intro D sub u e p t'
  cases t'
  exact Forest.arr (g (fun _ z => sub (List.mem_append_left _ z)) e .nil)
    (w (fun _ z => sub (List.mem_append_right _ z)) e .nil)

end TLCA12.Offset.Pattern.Parameter.Third
