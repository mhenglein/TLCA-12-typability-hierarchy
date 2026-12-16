import TLCA12.ParameterWitness

/-! Charge a trace to one member of a dictionary, up to an eventual
additive constant. The dictionary is independent of the stage. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {A B C : Ty K}

def Known (s t : KSub K K) (D : List (Ty K)) (A : Ty K) :=
  ∃ B ∈ D, ∃ c n : Nat, ∀ p q, n ≤ p → n ≤ q →
    trace s t A p q = trace s t B p q + c

theorem Known.member (h : A ∈ D) : Known s t D A :=
  ⟨A,h,0,0,fun _ _ _ _ => rfl⟩

theorem Known.conv (h : Known s t D A) (e : A.Conv B) : Known s t D B := by
  obtain ⟨C,m,c,n,u⟩ := h
  refine ⟨C,m,c,n,?_⟩
  intro p q l r
  exact (value_conv (Graph.Observe.conv t q (Graph.Observe.conv s p e))).symm.trans (u p q l r)

theorem Known.arr (h : Known s t D B) (A : Ty K) : Known s t D (.arr A B) := by
  obtain ⟨C,m,c,n,u⟩ := h
  refine ⟨C,m,c+1,n,?_⟩
  intro p q l r
  rw [← Nat.add_assoc,← u p q l r]
  simp only [trace,walk,Graph.Observe.arr]
  rfl

def testAt (s t : KSub K K) (D : List (Ty K)) (p q : Nat) : Rule K where
  P f g := f (zeros K) = g (zeros K) ∨
    ∃ (a : Ty K) (c : Nat), Known s t D a ∧
      ∀ ρ, f ρ = Nat.add (eval (walk s t a p q) ρ) c
  base := Or.inl rfl
  step := by
    rintro f g (e|⟨a,c,h,u⟩)
    · exact Or.inl (congrArg Nat.succ e)
    · exact Or.inr ⟨a,c+1,h,fun ρ => congrArg Nat.succ (u ρ)⟩

def Link (s t : KSub K K) (D : List (Ty K)) (a b : Con K i) :=
  ∀ p q, (testAt s t D p q).Tracks i (walk s t a p q) (walk s t b p q)

theorem Known.link (e : Known s t D A) (B : Ty K) : Link s t D A B :=
  fun _ _ => Or.inr ⟨A,0,e,fun _ => rfl⟩

theorem Known.follow (h : Commute s t) (u : Known s t D B) {p q c : Nat}
    (e : ∀ ρ, eval (walk s t A p q) ρ = Nat.add (eval (walk s t B p q) ρ) c) :
    Known s t D A := by
  obtain ⟨C,m,z,n,g⟩ := u
  refine ⟨C,m,z+c,max n (max p q),?_⟩
  intro i j hi hj
  have ext (a : Ty K) :
      eval (walk s t a p q) (env s t (i-p) (j-q) (zeros K)) = trace s t a i j := by
    rw [← eval_walk,eval_conv (walk_walk h a p q _ _),Nat.add_sub_of_le (by omega),
      Nat.add_sub_of_le (by omega)]
    rfl
  have w := e (env s t (i-p) (j-q) (zeros K))
  rw [ext,ext,g i j (by omega) (by omega)] at w
  exact w.trans (Nat.add_assoc _ z c)

theorem Link.known (h : Commute s t) (e : Link s t D A B) (b : B ∈ D) :
    Known s t D A := by
  by_cases eq : ∀ p q, trace s t A p q = trace s t B p q
  · exact ⟨B,b,0,0,fun p q _ _ => eq p q⟩
  obtain ⟨p,hp⟩ := Classical.not_forall.mp eq
  obtain ⟨q,hq⟩ := Classical.not_forall.mp hp
  rcases e p q with z|⟨a,c,u,v⟩
  · exact (hq z).elim
  · exact u.follow h v

theorem Link.ap {f g : Con K (.arr i j)} {a b : Con K i}
    (h : Link s t D f g) (u : Link s t D a b) : Link s t D (f.ap a) (g.ap b) := by
  intro p q
  rw [walk_ap,walk_ap]
  exact h p q (u p q)

end TLCA12.Offset.Pattern.Parameter.Raw
