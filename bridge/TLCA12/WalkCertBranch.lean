import TLCA12.WalkCertEnvelope

/-! A sharp reduction to one ray, including arbitrary branching
and merges, preserving all admissible orders and the typing tests. -/
namespace TLCA12.Offset.Pattern.Layered
open FomegaCollapse Scheme SpanTest Spine WalkRay
variable {V : Type}
variable {G : Net V} {H : V → Nat} {D : Nat → Nat} {r q : Nat}

def Witness (G : Net V) (r : Nat) :=
  ∃ (K : List Kind) (A : V → Ty K) (s : KSub K K),
    Bounded r K ∧ (∀ x, (A x).Fits r) ∧ KSub.Fits r s ∧
    Table G (fun x i => nf (iterate s i (A x)))

theorem witness (g : G.expand.Solution r) : Witness G r := by
  have v : OneSided G.expand r := (remove (G := G.expand) (fun x => G.level x.1)
    (by rintro _ _ _ ⟨_,_,rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩)
    (fun ⦃_ _⦄ e => G.next e.2)).mp g
  obtain ⟨K,A,s,k,p,u,f,h⟩ := v
  have t (x : V) (d : Nat) : (A (x,d)).Conv (pile d (A (x,0))) := by
    induction d with
    | zero => exact .refl _
    | succ d ih =>
      exact (f (a := (x,d)) (b := (x,d)) ⟨x,d,rfl,rfl,rfl⟩).trans (.arr ih ih)
  refine ⟨K,fun x => A (x,0),s,k,fun x => p _,u,?_⟩
  intro x d y e i
  have a := (h (x := (x,0)) (y := (y,d)) ⟨rfl,e⟩).trans (t y d)
  have z := nf_eq (Graph.Observe.conv s i a)
  rw [iterate_sub,pile_iter,nf_pile] at z
  exact z

theorem sufficient (p : Potential G H) (m : Envelope G H D) (g : Prefix D r) :
    G.expand.Solution r := by
  obtain ⟨K,A,s,k,f,u,t⟩ := g
  have cut (x) : ∃ B, nf (iterate s (G.level x) A) = pile (H x) B := by
    obtain ⟨B,e⟩ := t (G.level x)
    obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (m.covers x)
    rw [h,pile_add] at e
    exact ⟨_,e⟩
  let X := fun x => (cut x).choose
  have e (x) : (iterate s (G.level x) A).Conv (pile (H x) (X x)) := by
    change (iterate s (G.level x) A).Conv (pile _ (cut x).choose)
    rw [← (cut x).choose_spec]
    exact conv_nf _
  have fits (x) : (X x).Fits r := by
    have a := nf_fits (iterate_fits f u (G.level x))
    rw [(cut x).choose_spec] at a
    exact strip a
  refine ⟨K,fun x => pile x.2 (X x.1),s,KSub.identity,k,fun _ => pile_fits (fits _) _,
    u,fun ⦃_⦄ _ h => h,?_,?_,?_⟩
  · intro a
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rintro _ _ _ ⟨_,_,rfl,rfl,rfl⟩
    exact .refl _
  · rintro ⟨x,j⟩ ⟨y,d⟩ ⟨a,b⟩
    change j = 0 at a
    change G.edge x d y at b
    subst j
    rw [Con.sub_id]
    have z := e y
    rw [G.next b,p.step b,pile_add] at z
    have w := ((e x).sub s).symm.trans z
    rw [pile_sub] at w
    exact cancel w

theorem reduction (p : Potential G H) (m : Envelope G H D) :
    G.expand.Solution r ↔ (graph D).Solution r := by
  rw [prefix_iff]
  refine ⟨fun g => ?_,sufficient p m⟩
  obtain ⟨K,A,s,k,f,u,h⟩ := witness g
  exact ⟨K,A G.root,s,k,f _,u,h.at p m⟩

theorem reduce_iff : G.expand.Solution r ↔
    ∃ H D, Potential G H ∧ Envelope G H D ∧ (graph D).Solution r := by
  refine ⟨fun g => ?_,fun ⟨_,_,p,m,h⟩ => (reduction p m).mpr h⟩
  obtain ⟨_,_,_,_,_,_,u⟩ := witness g
  obtain ⟨H,p,b⟩ := u.bounded
  obtain ⟨D,m⟩ := envelope p b
  exact ⟨H,D,p,m,(reduction p m).mp g⟩

def Bound (G : Net V) (H : V → Nat) (q : Nat) :=
  ∃ a b : Nat, ∀ x, H x ≤ tower q (a+b*G.level x)

theorem Bound.localBound (h : Bound G H q) : Local G H := by
  obtain ⟨a,b,u⟩ := h
  exact fun n => ⟨tower q (a+b*n),fun x l => Nat.le_trans (u x)
    (tower_mono _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _))⟩

theorem bound_iff (m : Envelope G H D) : Growth D q ↔ Bound G H q := by
  constructor
  · rintro ⟨a,b,u⟩
    exact ⟨a,b,fun x => Nat.le_trans (m.covers x) (u _)⟩
  · rintro ⟨a,b,u⟩
    refine ⟨a,b,fun n => ?_⟩
    obtain ⟨x,l,g⟩ := (m n).2
    rw [← g]
    exact Nat.le_trans (u x) (tower_mono _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _))

theorem fixed (h : ∀ d, (graph d).Solution r ↔ Growth d q) :
    G.expand.Solution r ↔ ∃ H, Potential G H ∧ Bound G H q := by
  rw [reduce_iff]
  refine ⟨fun ⟨H,D,p,m,u⟩ => ⟨H,p,(bound_iff m).mp ((h D).mp u)⟩,?_⟩
  rintro ⟨H,p,b⟩
  obtain ⟨D,m⟩ := envelope p b.localBound
  exact ⟨H,D,p,m,(h D).mpr ((bound_iff m).mpr b)⟩

theorem linear_iff :
    G.expand.Solution 0 ↔ ∃ H, Potential G H ∧ Bound G H 0 :=
  fixed fun _ => zero_iff

theorem first_iff :
    G.expand.Solution 1 ↔ ∃ H, Potential G H ∧ Bound G H 0 :=
  fixed fun _ => one_iff

theorem second_iff :
    G.expand.Solution 2 ↔ ∃ H, Potential G H ∧ Bound G H 1 :=
  fixed fun _ => two_iff

theorem exists_iff :
    (∃ r, G.expand.Solution r) ↔ ∃ H q, Potential G H ∧ Bound G H q := by
  constructor
  · rintro ⟨r,u⟩
    obtain ⟨H,D,p,m,v⟩ := reduce_iff.mp u
    exact ⟨H,r,p,(bound_iff m).mp (graph_iff.mp v).growth⟩
  · rintro ⟨H,q,p,b⟩
    obtain ⟨D,m⟩ := envelope p b.localBound
    obtain ⟨r,h⟩ := criterion.mpr ⟨q,(bound_iff m).mpr b⟩
    exact ⟨r,(reduction p m).mpr h⟩

theorem judgement_iff (p : Potential G H) (m : Envelope G H D) :
    Tiny G.expand r ↔ Judgements D r :=
  tiny_iff.trans ((reduction p m).trans (graph_iff.trans judgement.symm))

theorem tests_iff :
    (∃ r, Tiny G.expand r) ↔ ∃ H q, Potential G H ∧ Bound G H q :=
  (exists_congr fun _ => tiny_iff).trans exists_iff

end TLCA12.Offset.Pattern.Layered
