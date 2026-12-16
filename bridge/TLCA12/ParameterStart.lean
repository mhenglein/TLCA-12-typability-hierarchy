import TLCA12.ParameterMachine

/-! Allocate the final registers and the carry substitution at the
advertised order. The number of low phases is arbitrary here. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

theorem start (r : h+1 < L) :
    ∃ (K : List Kind) (s t : KSub K K) (X : Stage K h 0),
      K.length = L ∧ mass K = L * 2^(h+1) ∧ Machine (h+1) (imageCost (h+1)) s t ∧
      X.Small (h+1) (bound (h+1)) L ∧ X.Flow L s t ∧ t = KSub.identity := by
  let xs := List.range L
  let K := Pattern.env (Reg (h+1)) xs
  let P := Pattern.name (Reg (h+1)) xs
  let shift (p : Nat) := if p+1 < L then P (p+1) else carry (h+1) (P 0)
  let s : KSub K K := Pattern.put shift xs
  have m (p : Nat) (l : p < L) : p ∈ xs := List.mem_range.mpr l
  have o (p : Nat) (l : p < L) : (P p).Fits 2 :=
    Pattern.name.ok (bank_low _ (Nat.zero_le _)) (m p l)
  have u (p : Nat) (l : p < L) : size (P p) = 1 := name_size _ (m p l)
  have z := u 0 (by omega)
  have b (p : Nat) : (shift p).Fits 2 ∧ size (shift p) ≤ imageCost (h+1) := by
    refine ⟨?_,Nat.le_trans ?_ (imageCost_ends _)⟩
    · unfold shift
      split
      · exact o _ (by assumption)
      · exact carry_ok (o _ (by omega))
    · unfold shift
      split
      · rw [u _ (by assumption)];omega
      · rw [carry_size,z];omega
  have low : Bounded 2 K := Pattern.env.ok xs (bank_low _ (Nat.zero_le _))
  refine ⟨K,s,KSub.identity,Stage.terminal h P,?_,?_,?_,Stage.terminal_ok P o u,
    Stage.terminal_flow r P s (fun p l => Pattern.name.sub shift (m p l)),rfl⟩
  · simp only [K,Pattern.env,xs,List.length_map,List.length_range]
  · change mass (Pattern.env (Reg (h+1)) (List.range L)) = _
    rw [mass_env,List.length_range]
  refine ⟨low,?_,Pattern.put.ok (fun p => (b p).1) xs,?_,?_,?_,?_⟩
  · intro j w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
    exact Nat.le_of_eq (header_size _)
  · intro j x e;exact e
  · intro j x
    refine ⟨put_price (fun p => (b p).2) xs x,?_⟩
    change 1 ≤ imageCost (h+1)
    exact Nat.le_trans (by omega) (imageCost_ends _)
  · intro j x
    rw [Con.sub_id]
    exact .refl _
  · intro i w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
    exact ⟨h+1,Nat.le_refl _,rfl⟩

end TLCA12.Offset.Pattern.Parameter.Motion
