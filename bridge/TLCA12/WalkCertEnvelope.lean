import TLCA12.WalkCertLayer

/-! The largest depth of duplication seen by each level can be
unbounded at one fixed level. Exactly this extra obstruction remains
when solving only the independent power equations. -/
namespace TLCA12.Offset.Pattern.Layered
open FomegaCollapse Scheme SpanTest Spine WalkRay
variable {V : Type}
variable {K : List Kind} {G : Net V} {H : V → Nat} {D : Nat → Nat} {x : V}

def Local (G : Net V) (H : V → Nat) :=
  ∀ n, ∃ b, ∀ x, G.level x ≤ n → H x ≤ b

def Envelope (G : Net V) (H : V → Nat) (D : Nat → Nat) :=
  ∀ n, (∀ x, G.level x ≤ n → H x ≤ total D n) ∧
    ∃ x, G.level x ≤ n ∧ H x = total D n

theorem maximum (P : Nat → Prop) (init : P 0) (n : Nat) (b : ∀ k, P k → k ≤ n) :
    ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  induction n with
  | zero => exact ⟨_,init,b⟩
  | succ n ih =>
    by_cases p : P (n+1)
    · exact ⟨_,p,b⟩
    exact ih (fun j q => by
      have := b j q
      have z : j ≠ n+1 := fun e => p (e ▸ q)
      omega)

theorem root_level {i} (t : Path G.edge G.root x i) (l : G.level x ≤ 0) : x = G.root := by
  cases t with
  | start => rfl
  | step _ e => rw [G.next e] at l; omega

theorem envelope (p : Potential G H) (b : Local G H) : ∃ D, Envelope G H D := by
  let P := fun n i => ∃ x, G.level x ≤ n ∧ H x = i
  have u (n) : ∃ k, P n k ∧ ∀ j, P n j → j ≤ k := by
    obtain ⟨m,e⟩ := b n
    refine maximum (P n) ⟨G.root,by rw [G.start]; omega,p.root⟩ m ?_
    rintro _ ⟨x,l,rfl⟩
    exact e x l
  let M := fun n => (u n).choose
  have h (n) : P n (M n) := (u n).choose_spec.1
  have top (n) : ∀ x, G.level x ≤ n → H x ≤ M n :=
    fun x e => (u n).choose_spec.2 _ ⟨x,e,rfl⟩
  let D := fun n => M (n+1) - M n
  have t (n) : total D n = M n := by
    induction n with
    | zero =>
      obtain ⟨x,l,e⟩ := h 0
      rw [root_level (G.reach x).choose_spec l,p.root] at e
      exact e
    | succ n ih =>
      obtain ⟨x,l,e⟩ := h n
      have := top (n+1) x (by omega)
      rw [total,ih]
      unfold D
      omega
  exact ⟨D,fun n => by rw [t]; exact ⟨top n,h n⟩⟩

theorem Envelope.covers (p : Envelope G H D) (x : V) : H x ≤ total D (G.level x) :=
  (p _).1 x (Nat.le_refl _)

def Table (G : Net V) (A : V → Nat → Ty K) :=
  ∀ ⦃x d y⦄, G.edge x d y → ∀ i, A x (i+1) = pile d (A y i)

variable {A : V → Nat → Ty K}

theorem Table.path (q : Table G A) {h : Nat} (u : Path G.edge G.root x h) (i : Nat) :
    A G.root (G.level x + i) = pile h (A x i) := by
  induction u generalizing i with
  | start => rw [G.start,Nat.zero_add]; rfl
  | @step x h d y _ l ih =>
    rw [G.next l,show G.level x+1+i = G.level x+(i+1) by omega,ih,q l,pile_add]

theorem Table.bounded (q : Table G A) :
    ∃ H, Potential G H ∧ Local G H := by
  let H := fun x => (G.reach x).choose
  have path (x) : Path G.edge G.root x (H x) := (G.reach x).choose_spec
  have eq {x i} (e : Path G.edge G.root x i) : H x = i := by
    have h := congrArg value ((q.path (path x) 0).symm.trans (q.path e 0))
    rw [pile_value,pile_value] at h
    omega
  refine ⟨H,⟨eq .start,fun ⦃x _ _⦄ e => eq (.step (path x) e)⟩,?_⟩
  intro n
  refine ⟨value (A G.root n),fun x l => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [q.path (path x),pile_value]
  omega

theorem Table.at (q : Table G A) (p : Potential G H)
    (m : Envelope G H D) (n : Nat) : ∃ B, A G.root n = pile (total D n) B := by
  obtain ⟨x,l,u⟩ := (m n).2
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨h,t⟩ := G.reach x
  have g := q.path t i
  rw [← along p t,u,← e] at g
  exact ⟨_,g⟩

theorem grid_iff : Grid G.expand ↔ ∃ H, Potential G H ∧ Local G H := by
  constructor
  · rintro ⟨A,_,f,g⟩
    have t (x : V) (d i j : Nat) : A (x,d) i j = pile d (A (x,0) i j) := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [f (a := (x,d)) (b := (x,d)) ⟨x,d,rfl,rfl,rfl⟩,ih]
        rfl
    apply Table.bounded (A := fun x i => A (x,0) i (G.level x))
    intro x d y e i
    dsimp only
    rw [g (x := (x,0)) (y := (y,d)) ⟨rfl,e⟩,t y d,G.next e]
  · rintro ⟨H,p,b⟩
    obtain ⟨D,h⟩ := envelope p b
    let W := fun x i => total D (G.level x+i) - H x
    refine ⟨fun x i _ => pile x.2 (pile (W x.1 i) (defaultTy [])),
      fun _ _ _ => pile_fits (pile_fits
        (show (defaultTy []).Fits 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) _) _,?_,?_⟩
    · rintro _ _ _ ⟨v,k,rfl,rfl,rfl⟩ i j
      rfl
    · rintro ⟨x,k⟩ ⟨y,d⟩ ⟨l,e⟩ i j
      change k = 0 at l
      change G.edge x d y at e
      subst k
      have u : W x (i+1) = d + W y i := by
        have b := (h (G.level y+i)).1 y (by omega)
        unfold W
        rw [show G.level x + (i+1) = G.level y + i by rw [G.next e]; omega]
        rw [p.step e] at b ⊢
        omega
      change pile (W x (i+1)) _ = pile d (pile (W y i) _)
      rw [u,pile_add]

end TLCA12.Offset.Pattern.Layered
