import TLCA12.PatternCriterion

/-! On a graph graded by two nonnegative powers, commuting solutions
are equivalent to local finite descent heights, at every order.
The bounds may depend on the vertex. -/
namespace TLCA12.Offset.Pattern.Graded
open FomegaCollapse Scheme SpanTest
variable {V : Type} {G : Graph V} {r : Nat}
variable {x y a b : V} {i : Int}

structure Grade (G : Graph V) where
  left : V → Nat
  right : V → Nat
  ask : ∀ ⦃x y⦄, G.ask x y → left x = left y + 1 ∧ right y = right x + 1
  fork : ∀ ⦃x a b⦄, G.fork x a b →
    left a = left x ∧ left b = left x ∧ right a = right x ∧ right b = right x

structure Heights (G : Graph V) where
  val : V → Nat
  link : ∀ ⦃x i y⦄, G.Link x i y → val x = val y
  fork : ∀ ⦃x a b⦄, G.fork x a b → val a < val x ∧ val b < val x

theorem necessary (w : Grade G) (h : G.Solution r) : Nonempty (Heights G) := by
  obtain ⟨K,A,s,t,_,_,_,_,c,f,g⟩ := h
  let B := fun v => Graph.Observe.atPower A s t v (w.left v) (w.right v)
  have arr ⦃x a b⦄ (p : G.fork x a b) : B x = .arr (B a) (B b) := by
    obtain ⟨l,u,m,n⟩ := w.fork p
    unfold B
    rw [l,u,m,n]
    exact Graph.Observe.fork (f p) s t _ _
  have eq ⦃x i y⦄ (e : G.Link x i y) : B x = B y := by
    induction e with
    | same => rfl
    | @edge v z p =>
      obtain ⟨l,u⟩ := w.ask p
      simp only [B,Graph.Observe.atPower,Int.toNat_natCast,l,u]
      exact Spine.nf_eq (Graph.Observe.powers c (g p) _ _)
    | rev _ ih => exact ih.symm
    | add _ _ ih jh => exact ih.trans jh
    | left _ p q ih => exact (Con.arr.inj ((arr p).symm.trans (ih.trans (arr q)))).1
    | right _ p q ih => exact (Con.arr.inj ((arr p).symm.trans (ih.trans (arr q)))).2
  refine ⟨⟨fun v => Spine.height (B v),fun ⦃_ _ _⦄ e => congrArg Spine.height (eq e),?_⟩⟩
  intro x a b p
  rw [arr p,Spine.height]
  omega

def Branch (G : Graph V) (x a b : V) :=
  ∃ i y, G.Link x i y ∧ G.fork y a b

inductive Read (G : Graph V) : V → Ty [] → Prop
  | leaf {x : V} : (∀ a b, ¬ Branch G x a b) → Read G x (defaultTy [])
  | arr {x a b : V} {A B : Ty []} : Branch G x a b → Read G a A → Read G b B → Read G x (.arr A B)

theorem Branch.move (p : Branch G x a b) (e : G.Link x i y) : Branch G y a b := by
  obtain ⟨_,_,l,u⟩ := p
  exact ⟨_,_,e.rev.add l,u⟩

theorem total (h : Heights G) (x : V) : ∃ A, Read G x A := by
  suffices ∀ m, ∀ v, h.val v < m → ∃ A, Read G v A from this _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro v hv; omega
  | succ m ih =>
    intro v hv
    by_cases p : ∃ a b, Branch G v a b
    · obtain ⟨a,b,i,y,l,u⟩ := p
      have := h.link l
      have := h.fork u
      obtain ⟨_,s⟩ := ih a (by omega)
      obtain ⟨_,t⟩ := ih b (by omega)
      exact ⟨_,.arr ⟨i,y,l,u⟩ s t⟩
    · exact ⟨_,.leaf (fun a b u => p ⟨a,b,u⟩)⟩

theorem Read.ok {A} (p : Read G x A) : A.Fits r := by
  induction p with
  | leaf => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | arr _ _ _ l u => exact ⟨l,u⟩

theorem unique {A B} (p : Read G x A) (q : Read G y B) (e : G.Link x i y) : A = B := by
  induction p generalizing y i B with
  | leaf h =>
    cases q with
    | leaf => rfl
    | arr v _ _ => exact (h _ _ (v.move e.rev)).elim
  | arr h _ _ l u =>
    cases q with
    | leaf v => exact (v _ _ (h.move e)).elim
    | arr v a b =>
      obtain ⟨_,_,c,f⟩ := h
      obtain ⟨_,_,d,g⟩ := v
      have r := (c.rev.add e).add d
      rw [l a (.left r f g),u b (.right r f g)]

theorem sufficient (h : Heights G) (r : Nat) : G.Solution r := by
  let A := fun v => (total h v).choose
  have p (v) : Read G v (A v) := (total h v).choose_spec
  refine ⟨[],A,KSub.identity,KSub.identity,by simp [Bounded],fun v => (p v).ok,
    fun ⦃_⦄ _ l => l,fun ⦃_⦄ _ l => l,fun _ => .refl _,?_,?_⟩
  · intro x a b f
    have t : Read G x (.arr (A a) (A b)) := .arr ⟨_,x,.same _,f⟩ (p a) (p b)
    rw [unique (p x) t (.same _)]
    exact .refl _
  · intro x y f
    rw [Con.sub_id,Con.sub_id,unique (p x) (p y) (.edge f)]
    exact .refl _

theorem criterion (w : Grade G) : G.Solution r ↔ Nonempty (Heights G) :=
  ⟨necessary w,fun ⟨h⟩ => sufficient h _⟩

end TLCA12.Offset.Pattern.Graded
