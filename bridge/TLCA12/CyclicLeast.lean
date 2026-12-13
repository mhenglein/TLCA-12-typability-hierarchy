import TLCA12.CyclicSharp

/-! The projected minima are attained simultaneously. The resulting
schedule is least up to adjacent swaps of independent letters. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}
  {a b : X} {xs : List V}

theorem scan_size {B : Nat} (cap : ∀ v, ∀ e ∈ G.slots v, width a b G.take e ≤ B)
    (n : Nat) (v : V) : (scan a b G n v).length ≤ n * B := by
  induction n generalizing v with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,update,Nat.succ_mul]
    split
    · simp
    next ne =>
      let e := (G.slots v).maxOn (fun e => (block a b G (scan a b G n) e).length) ne
      have ht := cap v e List.maxOn_mem
      have hs := ih (G.src e)
      change (block a b G (scan a b G n) e).length ≤ n * B + B
      rw [block,List.length_append,List.length_drop]
      unfold width at ht
      omega

theorem canonical (nodup : xs.Nodup) (all : ∀ u, u ∈ xs) (ports : FiniteGraph E)
    (ok : Schedulable D G) :
    ∃ z, (∀ v, Aligned D G z v) ∧
      (∀ a b, D.dep a b → ∀ v, watch a b (z v) = scan a b G xs.length v) ∧
      (∀ w, (∀ v, Aligned D G w v) → ∀ v, ∃ q, Same D (w v) (z v ++ q)) := by
  have fin : FiniteGraph V := ⟨xs,nodup,all⟩
  have solutions := (Cyclic.schedule_iff fin ports).mp ok
  obtain ⟨z,lo,h⟩ := alignedBelow fin solutions
  have eq (a b : X) (dep : D.dep a b) (v : V) :
      watch a b (z v) = scan a b G xs.length v := by
    obtain ⟨s,t,p⟩ := solutions a b dep
    have up := lo a b dep s t p v
    have low := scan_le (G := G) (s := fun u => watch a b (z u))
      (a := a) (b := b) (projected h dep) xs.length v
    rw [← scan_eq p xs all (Nat.le_refl _)] at up
    exact up.eq_of_length_le low.length_le
  refine ⟨z,h,eq,?_⟩
  intro w hw v
  apply divides
  intro a b dep
  rw [eq a b dep v]
  exact scan_le (G := G) (s := fun u => watch a b (w u)) (projected hw dep) _ _

end TLCA12.Offset.Cyclic
