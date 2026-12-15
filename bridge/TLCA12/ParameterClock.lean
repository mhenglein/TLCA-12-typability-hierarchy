import TLCA12.ParameterTrip

/-! Work backwards from the final registers. Each clock step adds
one finite layer, without substituting the preceding action images into
the new ones. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {j : Nat} {s t : KSub V V}

def unpack (f : Nat → (Panel a j).Val V) : Stage V a j :=
  ⟨fun p => (f p).1,fun p d => if d then (f p).2.2 else (f p).2.1⟩

theorem previous (X : Stage V (a+1) j) (l : a+2 < L) (m : j ≤ q)
    (d : Machine q (imageCost q) s t) (o : X.Small q (bound q) L) (e : X.Flow L s t)
    (pace : X.Paced q L t) :
    ∃ (W : List Kind) (S T : KSub W W) (Y : Stage W a (j+1)),
      W.length = L * (3*a+(j+1)+4) + V.length ∧
      mass W = L * (4*2^a+(j+1)) + mass V ∧
      Machine q (imageCost q) S T ∧ Y.Small q 1 L ∧ Y.Flow L S T ∧ Y.Paced q L T := by
  obtain ⟨W,S,T,ρ,z,r,massEq,k,w,u,v,follow⟩ := Bundle.many (x := Panel a (j+1))
    (by omega : 0 < L) d (f := fun p => X.offer L p 1) (g := fun p => X.offer L p 0)
    (fun _ r => offer_ok o m l r (Nat.le_refl _)) (fun _ r => offer_ok o m l r (by decide))
    (fun _ r => offer_square e r)
  rw [panel_nodes] at r
  rw [Bundle.weight_panel] at massEq
  exact ⟨W,S,T,unpack z,r,massEq,k,w,next_flow (X := X) (ρ := ρ) (Y := unpack z) u v l,
    previous_paced pace m (Y := unpack z) w follow⟩

theorem mass_step (l : mass K + L*(4*2^(a+1)) ≤ L*(6*2^(a+(j+1))+2^j))
    (v : mass W = L * (4*2^a+(j+1)) + mass K) :
    mass W + L*(4*2^a) ≤ L*(6*2^(a+(j+1))+2^(j+1)) := by
  have b := Nat.mul_le_mul_left L (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  rw [Nat.pow_succ 2 a,← Nat.mul_assoc 4 (2^a) 2] at l
  rw [v,Nat.mul_add L (4*2^a),Nat.pow_succ 2 j,Nat.mul_add L (6*2^(a+(j+1))),
    ← Nat.mul_assoc L (2^j) 2]
  rw [Nat.mul_add L (6*2^(a+(j+1))),← Nat.mul_assoc L (4*2^a) 2] at l
  omega

theorem build (r : a+j+1 < L) :
    ∃ (K : List Kind) (s t : KSub K K) (X : Stage K a j),
      K.length ≤ L + j*(L*(3*(a+j)+4)) ∧
      mass K + L*(4*2^a) ≤ L*(6*2^(a+j)+2^j) ∧
      Machine (a+j+1) (imageCost (a+j+1)) s t ∧
      X.Small (a+j+1) (bound (a+j+1)) L ∧
      (0 < j → X.Small (a+j+1) 1 L) ∧ X.Flow L s t ∧ X.Paced (a+j+1) L t := by
  induction j generalizing a with
  | zero =>
    obtain ⟨K,s,t,X,l,z,d,o,e,rfl⟩ := start r
    refine ⟨K,s,KSub.identity,X,by rw [l,Nat.zero_mul];omega,?_,d,o,fun h => by omega,e,stationary o⟩
    rw [z,← Nat.mul_add,Nat.pow_succ,Nat.add_zero a]
    apply Nat.mul_le_mul_left
    omega
  | succ j ih =>
    obtain ⟨K,s,t,X,l,z,d,o,_,e,pace⟩ := ih (a := a+1) (by omega)
    rw [show a+1+j = a+(j+1) by omega] at l z d o pace
    obtain ⟨W,S,T,Y,v,g,k,w,u,bill⟩ := previous X (by omega) (by omega) d o e pace
    refine ⟨W,S,T,Y,?_,mass_step z g,k,fun i b => Bundle.raise (w i b) (by unfold bound;omega),fun _ => w,u,bill⟩
    rw [v,Nat.succ_mul j]
    have c := Nat.mul_le_mul_left L (by omega : 3*a+(j+1)+4 ≤ 3*(a+(j+1))+4)
    omega

theorem begin_flow (r : h+1 < L) :
    ∃ (K : List Kind) (s t : KSub K K) (X : Stage K 0 h),
      K.length ≤ L + h*(L*(3*h+4)) ∧ mass K ≤ L*(8*2^h) ∧
      Machine (h+1) (imageCost (h+1)) s t ∧
      X.Small (h+1) 7 L ∧ X.Flow L s t ∧ Stops t h ∧
      ∀ m, Cheap (after t m) (sideBill (h+1) m) := by
  obtain ⟨K,s,t,X,l,z,d,o,y,e,pace⟩ := build (a := 0) (j := h) (by omega : 0+h+1 < L)
  rw [Nat.zero_add] at l z d o y pace
  refine ⟨K,s,t,X,l,?_,d,?_,e,pace.stop,pace.sizes⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) z)
      (Nat.mul_le_mul_left _ (by omega))
  by_cases u : 0 < h
  · exact fun i b => Bundle.raise (y u i b) (by decide)
  · obtain rfl : h = 0 := by omega
    exact o

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
