import TLCA12.WalkCertBranch

/-! Every finite request subset works when a potential exists, with
all the auxiliary forks retained. The grid can still fail. Even with
a grid and order zero on *every* infinite directed path, the whole
network can fail at every order. -/
namespace TLCA12.Offset.Pattern.Layered
open FomegaCollapse Scheme SpanTest Spine WalkRay
variable {V : Type}
variable {G : Net V} {H : V → Nat}

def portion (G : Net V) (H : V → Nat) (b : Nat) : Graph (V × Nat) where
  fork := G.expand.fork
  ask x y := G.expand.ask x y ∧ H y.1 ≤ b

theorem finite (p : Potential G H) (b : Nat) : (portion G H b).Solution 0 := by
  let X := fun x => pile (b-H x) (defaultTy [])
  refine ⟨[],fun x => pile x.2 (X x.1),KSub.identity,KSub.identity,by simp [Bounded],
    fun _ => pile_fits (pile_fits (show (defaultTy []).Fits 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) _) _,
    fun ⦃_⦄ _ h => h,fun ⦃_⦄ _ h => h,fun _ => .refl _,?_,?_⟩
  · rintro _ _ _ ⟨_,_,rfl,rfl,rfl⟩
    exact .refl _
  · rintro ⟨x,k⟩ ⟨y,d⟩ ⟨⟨a,e⟩,h⟩
    change k = 0 at a
    change G.edge x d y at e
    change H y ≤ b at h
    subst k
    rw [Con.sub_id,Con.sub_id]
    change (X x).Conv (pile d (X y))
    unfold X
    have t := p.step e
    rw [show b - H x = d + (b - H y) by omega,pile_add]
    exact .refl _

theorem finite_tiny (p : Potential G H) (b : Nat) : Tiny (portion G H b) 0 :=
  tiny_iff.mpr (finite p b)

def fan : Net Nat where
  root := 0
  level := fun n => if n = 0 then 0 else 1
  edge := fun x d y => x = 0 ∧ d = y ∧ 0 < y
  start := rfl
  next := by rintro _ d _ ⟨rfl,rfl,h⟩; simp [show d ≠ 0 by omega]
  reach := by
    rintro (_|n)
    · exact ⟨0,.start⟩
    · exact ⟨_,.step (d := n+1) .start ⟨rfl,rfl,by omega⟩⟩

theorem fan_potential : Potential fan id where
  root := rfl
  step := by rintro _ _ y ⟨rfl,rfl,_⟩; exact (Nat.zero_add _).symm

theorem fan_fails : ¬Grid fan.expand := by
  intro h
  obtain ⟨H,p,b⟩ := grid_iff.mp h
  rw [unique p fan_potential] at b
  obtain ⟨k,g⟩ := b 1
  exact Nat.not_succ_le_self k (g (k+1) (by simp [fan]))

end TLCA12.Offset.Pattern.Layered
