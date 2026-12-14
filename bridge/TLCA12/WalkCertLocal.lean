import TLCA12.PatternCriterion

/-! A local, one-sided certificate for the universal walk conditions.
Every check is on requests, forks, or pairs of forks. There is no
requirement that the supplied partition be the finest possible. -/
namespace TLCA12.Offset.Pattern.WalkCert
variable {V : Type} {G : Graph V}

structure Label where
  id : Nat
  loose : Bool
  rank : Nat
  positive : Bool
  potential : Int
  plus : Bool
  minus : Bool
  deriving DecidableEq, Repr

structure Row where
  label : Label
  offset : Int
  deriving DecidableEq, Repr

abbrev Link (x : Row) (k : Int) (y : Row) :=
  x.label = y.label ∧ (x.label.loose = false → x.offset + k = y.offset)

abbrev Project (x y a b : Row) :=
  x.label = y.label → a.label = b.label ∧
    (a.label.loose = false → x.label.loose = false ∧ a.offset - x.offset = b.offset - y.offset)

abbrev Pass (x y : Label) :=
  (x.plus = true → y.plus = true) ∧ (x.minus = true → y.minus = true)

abbrev Single (x : Label) := x.plus = x.positive ∧ x.minus = !x.positive

def rate (n : Nat) (x : Label) : Int := if x.positive then n else -(n : Int)

def cost (n : Nat) (x : Row) (k : Int) (y : Row) :=
  rate n x.label * (x.offset + k - y.offset) + x.label.potential - y.label.potential

abbrev Move (n : Nat) (align : Bool) (x : Row) (k : Int) (y : Row) :=
  (align = true → Pass x.label y.label) ∧
  y.label.rank ≤ x.label.rank ∧
  (y.label.rank = x.label.rank →
    x.label.loose = false ∧ y.label.loose = false ∧ x.label.positive = y.label.positive ∧
    (align = true → Single x.label ∧ Single y.label) ∧ 0 < cost n x k y)

structure Valid (G : Graph V) (n : Nat) (align : Bool) (f : V → Row) : Prop where
  ask : ∀ ⦃x y⦄, G.ask x y → Link (f x) 1 (f y)
  fork : ∀ ⦃x a b⦄, G.fork x a b → Move n align (f x) 0 (f a) ∧ Move n align (f x) 0 (f b)
  cancel : ∀ ⦃x a b y c d⦄, G.fork x a b → G.fork y c d →
    Project (f x) (f y) (f a) (f c) ∧ Project (f x) (f y) (f b) (f d)

variable {x y z a b : Row} {i j : Int} {n : Nat} {align : Bool}

theorem project (e : Link x i y) (p : Project x y a b) : Link a i b := by
  obtain ⟨h,u⟩ := p e.1
  refine ⟨h,fun v => ?_⟩
  obtain ⟨l,g⟩ := u v
  have := e.2 l
  omega

theorem links {f : V → Row} (h : Valid G n align f) {u v} (e : G.Link u i v) :
    Link (f u) i (f v) := by
  induction e with
  | same => exact ⟨rfl,fun _ => Int.add_zero _⟩
  | edge e => exact h.ask e
  | rev _ ih =>
    refine ⟨ih.1.symm,fun p => ?_⟩
    have := ih.2 (by rwa [ih.1])
    omega
  | add _ _ ih jh =>
    refine ⟨ih.1.trans jh.1,fun p => ?_⟩
    have := ih.2 p
    have := jh.2 (by rwa [← ih.1])
    omega
  | left _ e g ih => exact project ih (h.cancel e g).1
  | right _ e g ih => exact project ih (h.cancel e g).2

theorem pre (e : Link x i y) (p : Move n align y j z) : Move n align x (i+j) z := by
  refine ⟨by rw [e.1]; exact p.1,by rw [e.1]; exact p.2.1,fun a => ?_⟩
  obtain ⟨u,v,s,b,h⟩ := p.2.2 (by rwa [← e.1])
  have l := e.2 (by rwa [e.1])
  unfold cost
  rw [e.1,← Int.add_assoc,l]
  exact ⟨u,v,s,b,h⟩

theorem post (p : Move n align x i y) (e : Link y j z) : Move n align x (i+j) z := by
  refine ⟨by rw [← e.1]; exact p.1,by rw [← e.1]; exact p.2.1,fun a => ?_⟩
  obtain ⟨u,v,s,b,h⟩ := p.2.2 (by rwa [e.1])
  have l := e.2 v
  unfold cost
  rw [← e.1,show x.offset + (i+j) - z.offset = x.offset + i - y.offset by omega]
  exact ⟨u,v,s,b,h⟩

theorem join (p : Move n align x i y) (q : Move n align y j z) :
    Move n align x (i+j) z := by
  refine ⟨fun e => ⟨fun g => (q.1 e).1 ((p.1 e).1 g),fun g => (q.1 e).2 ((p.1 e).2 g)⟩,
    Nat.le_trans q.2.1 p.2.1,fun a => ?_⟩
  have l := p.2.1
  have r := q.2.1
  obtain ⟨u,_,s,b,h⟩ := p.2.2 (by omega)
  obtain ⟨_,v,t,c,k⟩ := q.2.2 (by omega)
  refine ⟨u,v,s.trans t,fun e => ⟨(b e).1,(c e).2⟩,?_⟩
  have eq : rate n y.label = rate n x.label := by simp [rate,s]
  unfold cost at h k ⊢
  rw [eq] at k
  rw [show x.offset + (i+j) - z.offset =
    (x.offset + i - y.offset) + (y.offset + j - z.offset) by omega,Int.mul_add]
  omega

theorem walks {f : V → Row} (h : Valid G n align f) {u v} (e : G.Down u i v) :
    Move n align (f u) i (f v) := by
  induction e with
  | left e => exact (h.fork e).1
  | right e => exact (h.fork e).2
  | pre e _ ih => exact pre (links h e) ih
  | post _ e ih => exact post ih (links h e)
  | add _ _ ih jh => exact join ih jh

theorem positive (p : Move n align x i x) : 0 < i ↔ x.label.positive = true := by
  have h := (p.2.2 rfl).2.2.2.2
  simp only [cost,show x.offset+i-x.offset = i by omega,Int.add_sub_cancel,rate] at h
  split at h
  · rename_i a
    exact ⟨fun _ => a,fun _ => Int.lt_of_not_ge (fun l => Int.not_lt_of_ge
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) l) h)⟩
  · rename_i a
    refine ⟨fun l => ?_,fun e => (a e).elim⟩
    have := Int.mul_nonpos_of_nonpos_of_nonneg (show -(n : Int) ≤ 0 by omega) (Int.le_of_lt l)
    omega

variable {f : V → Row}

theorem Valid.safe (h : Valid G n align f) : G.Safe := by
  intro x g
  have e := ((walks h g).2.2 rfl).2.2.2.2
  simp [cost] at e

theorem Valid.aligned (h : Valid G n true f) : G.Aligned := by
  intro x y i j k a e b
  have p := walks h a
  have q := walks h b
  have r := (walks h e).1 rfl
  obtain ⟨c,d⟩ := r
  obtain ⟨u,v⟩ := ((p.2.2 rfl).2.2.2.1 rfl).1
  obtain ⟨w,z⟩ := ((q.2.2 rfl).2.2.2.1 rfl).1
  rw [positive p,positive q]
  rw [u,w] at c
  rw [v,z] at d
  exact ⟨c,fun a => by
    apply Classical.byContradiction
    intro ne
    have := d (by simp [ne])
    simp [a] at this⟩

end TLCA12.Offset.Pattern.WalkCert
