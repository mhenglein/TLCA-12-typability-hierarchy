import TLCA12.WalkCertFamily

/-! The two comparisons on costs must use identical projections,
including their offsets. A four-place relation enforces this. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response.Scale
open FomegaCollapse Spine
variable {K : List Kind} {i j k : Kind} {I : Type}
variable {C : Nat}

def Le (C a b : Nat) := a+1 ≤ (C+1)*(b+1)

theorem le_shift {a b : Nat} (h : Le C a b) : Le C (a+1) (b+1) := by
  unfold Le at *
  rw [Nat.mul_succ]
  omega

theorem le_self (a C : Nat) : Le C a a := by
  unfold Le
  rw [Nat.succ_mul]
  omega

def Four (C x y u v : Nat) :=
  Le C x u ∧ Le C y v ∧ ((x = y ∧ u = v) ∨ (x = u ∧ y = v))

theorem four_self (x C : Nat) : Four C x x x x :=
  ⟨le_self ..,le_self ..,.inl ⟨rfl,rfl⟩⟩

theorem four_succ {x y u v} (h : Four C x y u v) :
    Four C (x+1) (y+1) (u+1) (v+1) :=
  ⟨le_shift h.1,le_shift h.2.1,by rcases h.2.2 with h|h <;> simp [h]⟩

def Quad (C : Nat) : (k : Kind) → Dom k → Dom k → Dom k → Dom k → Prop
  | .star,x,y,u,v => Four C x y u v
  | .arr i j,f,g,h,k =>
    ∀ ⦃x y u v⦄, Good i x → Good i y → Good i u → Good i v →
      Quad C i x y u v → Quad C j (f x) (g y) (h u) (k v)

theorem quad_zero (C : Nat) (k : Kind) : Quad C k (zero k) (zero k) (zero k) (zero k) := by
  induction k with
  | star => exact four_self ..
  | arr i j _ ih => exact fun ⦃_ _ _ _⦄ _ _ _ _ _ => ih

def Q (C : Nat) (k : Kind) (x y u v : Dom k) :=
  Good k x ∧ Good k y ∧ Good k u ∧ Good k v ∧ Quad C k x y u v

theorem q_zero (C : Nat) (k : Kind) : Q C k (zero k) (zero k) (zero k) (zero k) :=
  ⟨good_zero _,good_zero _,good_zero _,good_zero _,quad_zero ..⟩

def Matches (C : Nat) (a b c d : Assignment K) :=
  ∀ ⦃k⦄ (x : KVar K k), Q C k (a x) (b x) (c x) (d x)

theorem under {a b c d : Assignment K} (h : Matches C a b c d)
    {x y u v : Dom k} (p : Q C k x y u v) :
    Matches C (bind a x) (bind b y) (bind c u) (bind d v) := by
  intro i w
  cases w with
  | top => exact p
  | old w => exact h w

theorem fundamental (A : Con K k) {a b c d : Assignment K} (h : Matches C a b c d) :
    Q C k (eval A a) (eval A b) (eval A c) (eval A d) := by
  induction A with
  | var x => exact h x
  | ap f x ih jh =>
    obtain ⟨w1,w2,w3,w4,w⟩ := ih h
    obtain ⟨v1,v2,v3,v4,v⟩ := jh h
    exact ⟨fun R => w1 R (v1 R),fun R => w2 R (v2 R),fun R => w3 R (v3 R),
      fun R => w4 R (v4 R),w v1 v2 v3 v4 v⟩
  | lam A ih =>
    refine ⟨good_eval _ (fun ⦃_⦄ x => (h x).1),good_eval _ (fun ⦃_⦄ x => (h x).2.1),
      good_eval _ (fun ⦃_⦄ x => (h x).2.2.1),good_eval _ (fun ⦃_⦄ x => (h x).2.2.2.1),?_⟩
    intro x y u v p q r s t
    exact (ih (under h ⟨p,q,r,s,t⟩)).2.2.2.2
  | arr _ _ _ ih =>
    obtain ⟨w1,w2,w3,w4,w⟩ := ih h
    exact ⟨fun R => R.succ (w1 R),fun R => R.succ (w2 R),fun R => R.succ (w3 R),
      fun R => R.succ (w4 R),four_succ w⟩
  | all i _ ih => exact ih (under h (q_zero C i))

def Inputs (C : Nat) : (k : Kind) → Args k → Args k → Args k → Args k → Prop
  | .star,_,_,_,_ => True
  | .arr i j,a,b,c,d => Q C i a.1 b.1 c.1 d.1 ∧ Inputs C j a.2 b.2 c.2 d.2

theorem test {f g u v : Dom k} (h : Quad C k f g u v) {a b c d}
    (p : Inputs C k a b c d) :
    Four C (read k f a) (read k g b) (read k u c) (read k v d) := by
  induction k with
  | star => exact h
  | arr i j _ ih =>
    obtain ⟨⟨a1,a2,a3,a4,q⟩,p⟩ := p
    exact ih (h a1 a2 a3 a4 q) p

theorem introQuad {f g u v : Dom k}
    (h : ∀ ⦃a b c d⦄, Inputs C k a b c d →
      Four C (read k f a) (read k g b) (read k u c) (read k v d)) :
    Quad C k f g u v := by
  induction k with
  | star => exact h (a := ()) (b := ()) (c := ()) (d := ()) trivial
  | arr i j _ ih =>
    intro x y w z e1 e2 e3 e4 e
    exact ih fun ⦃a b c d⦄ p => h (a := (x,a)) (b := (y,b)) (c := (w,c)) (d := (z,d))
      ⟨⟨e1,e2,e3,e4,e⟩,p⟩

theorem num (x : Nat) : Good .star x := by
  intro I R
  induction x with
  | zero => exact R.base
  | succ _ ih => exact R.succ ih

theorem inputs {a b c d : Args k} (e : k.order ≤ 1)
    (p : ∀ w ∈ slots k, Four C (w a) (w b) (w c) (w d)) : Inputs C k a b c d := by
  induction k with
  | star => trivial
  | arr i j _ ih =>
    obtain ⟨rfl,l⟩ := ground e
    rw [slots] at p
    exact ⟨⟨num _,num _,num _,num _,p _ List.mem_cons_self⟩,
      ih l fun w u => p _ (List.mem_cons_of_mem _ (List.mem_map_of_mem u))⟩

def sample : (k : Kind) → Nat → Args k
  | .star,_ => ()
  | .arr .star j,n => (n,sample j n)
  | .arr (.arr i j) k,n => (zero (.arr i j),sample k n)

theorem sample_slot (e : k.order ≤ 1) {w} (p : w ∈ slots k) (n : Nat) :
    w (sample k n) = n := by
  induction k with
  | star => simp [slots] at p
  | arr i j _ ih =>
    obtain ⟨rfl,l⟩ := ground e
    rw [slots] at p
    rcases List.mem_cons.mp p with rfl | t
    · rfl
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp t
    exact ih l m

theorem upper (a : Args k) : ∃ n, ∀ w ∈ slots k, w a ≤ n := by
  suffices ∀ l : List (Args k → Nat), ∃ n, ∀ w ∈ l, w a ≤ n from this _
  intro l
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons v l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨v a+n,fun w t => ?_⟩
    rcases List.mem_cons.mp t with rfl | p
    · omega
    · have := h _ p
      omega

theorem crossing (e : k.order ≤ 1) (a : Args k) :
    ∃ n, ∀ m ≥ n, Inputs C k a a (sample k m) (sample k m) := by
  obtain ⟨n,h⟩ := upper a
  refine ⟨n,fun m l => inputs e (fun w u => ?_)⟩
  rw [sample_slot e u]
  have v : Le C (w a) m := Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (h w u) l)) (le_self m C)
  exact ⟨v,v,.inl ⟨rfl,rfl⟩⟩

theorem squares (C : Nat) (e : k.order ≤ 1) (a b : Args k) :
    Inputs C k a b a b :=
  inputs e (fun _ _ => ⟨le_self ..,le_self ..,.inr ⟨rfl,rfl⟩⟩)

theorem tail_flat {f : Dom k} (e : k.order ≤ 1) (h : Good k f)
    {n : Nat} (eq : read k f (sample k n) = read k f (sample k (n+1))) : Flat k f := by
  rcases shape e h with ⟨d,u⟩|⟨w,p,d,u⟩
  · exact fun a b => (u a).trans (u b).symm
  · rw [u,u,sample_slot e p,sample_slot e p] at eq
    omega

theorem split {f g u v : Dom k} (e : k.order ≤ 1) (h : Q C k f g u v) :
    (Flat k f ∧ Flat k g ∧ Flat k u ∧ Flat k v) ∨ (f = g ∧ f = u ∧ g = v) := by
  obtain ⟨p,q,_,_,h⟩ := h
  have t (a b : Args k) := (test h (squares C e a b)).2.2
  by_cases left : f = u
  · subst u
    by_cases right : g = v
    · subst v
      by_cases mid : f = g
      · exact .inr ⟨mid,rfl,rfl⟩
      have ne := mt (ext (k := k) (f := f) (g := g)) mid
      obtain ⟨a,b⟩ := Classical.not_forall.mp ne
      obtain ⟨n,c⟩ := crossing (C := C) e a
      have y (m) (l : m ≥ n) := (test h (c m l)).2.2.resolve_left (fun z => b z.1)
      have x := y n (Nat.le_refl _)
      have z := y (n+1) (by omega)
      have w := tail_flat e p (x.1.symm.trans z.1)
      have w' := tail_flat e q (x.2.symm.trans z.2)
      exact .inl ⟨w,w',w,w'⟩
    · obtain ⟨b,r⟩ := Classical.not_forall.mp (mt (ext (k := k) (f := g) (g := v)) right)
      have z := (t (empty k) b).resolve_right (fun z => r z.2)
      exact (r (z.1.symm.trans z.2)).elim
  · obtain ⟨a,r⟩ := Classical.not_forall.mp (mt (ext (k := k) (f := f) (g := u)) left)
    have y (b) := (t a b).resolve_right (fun z => r z.1)
    have y' (b) (s) := (t s b).resolve_right (fun z =>
      r ((y b).1.trans (z.2.trans (y b).2.symm)))
    refine .inl ⟨fun x z => ?_,fun x z => ?_,fun x z => ?_,fun x z => ?_⟩
    · exact (y' a x).1.trans (y' a z).1.symm
    · exact (y x).1.symm.trans (y z).1
    · exact (y' a x).2.trans (y' a z).2.symm
    · exact (y x).2.symm.trans (y z).2

end TLCA12.Offset.Pattern.WalkRay.Response.Scale
