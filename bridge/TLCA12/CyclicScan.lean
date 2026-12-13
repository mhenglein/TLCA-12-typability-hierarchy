import TLCA12.CyclicValid

/-! A bounded synchronous prefix test. Each round takes a longest
incoming block at each vertex. No intermediate comparison is needed.
The final test checks all incoming blocks and all giving words. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {G : Diagram V E X} {a b : X} {s : V → List X} {t : V → Nat}

def update (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) : List X :=
  if h : G.slots v = [] then [] else
    block a b G s ((G.slots v).maxOn (fun e => (block a b G s e).length) h)

def scan (a b : X) (G : Diagram V E X) : Nat → V → List X
  | 0 => fun _ => []
  | n + 1 => update a b G (scan a b G n)

private theorem stepBound {y : V → List X} (ok : Valid a b G s)
    (le : ∀ u, y u <+: s u) (v : V) :
    update a b G y v <+: s v ∧
      ∀ e ∈ G.slots v, block a b G y e <+: update a b G y v := by
  have bound (e : E) (he : e ∈ G.slots v) : block a b G y e <+: s v :=
    (blockMono a b G e (le _)).trans (ok v e he).2
  unfold update
  split
  next empty => simp [empty]
  next ne =>
    let m := (G.slots v).maxOn (fun e => (block a b G y e).length) ne
    have high := bound m List.maxOn_mem
    refine ⟨high,fun e he => ?_⟩
    rcases List.prefix_or_prefix_of_prefix (bound e he) high with p|p
    · exact p
    · have eq := p.eq_of_length_le
        (List.le_apply_maxOn_of_mem (f := fun i => (block a b G y i).length) he)
      exact eq ▸ (List.prefix_refl (block a b G y m))

theorem scan_le (ok : Valid a b G s) (n : Nat) (v : V) : scan a b G n v <+: s v := by
  induction n generalizing v with
  | zero => exact List.nil_prefix
  | succ n ih => exact (stepBound ok ih v).1

private theorem reached (h : Solved a b G s t) (n : Nat)
    (v : V) (xs : List V) (size : xs.length ≤ n) (cover : ∀ u, t u ≤ t v → u ∈ xs) :
    s v <+: scan a b G n v := by
  classical
  induction n generalizing v xs with
  | zero =>
    have pos := List.length_pos_of_mem (cover v (Nat.le_refl _))
    omega
  | succ n ih =>
    have ok : Valid a b G s := fun u => (h u).2
    have high : ∀ e ∈ G.slots v, block a b G (scan a b G n) e <+: scan a b G (n+1) v :=
      (stepBound ok (scan_le ok n) v).2
    rcases (h v).1 with emp|⟨e,he,eq|⟨earlier,_,eq⟩⟩
    · rw [emp]
      exact List.nil_prefix
    · rw [eq]
      exact (List.prefix_append ..).trans (high e he)
    · have small : (xs.erase v).length ≤ n := by
        rw [List.length_erase_of_mem (cover v (Nat.le_refl _))]
        omega
      have keep : ∀ u, t u ≤ t (G.src e) → u ∈ xs.erase v := by
        intro u le
        have lt := Nat.lt_of_le_of_lt le earlier
        have ne : u ≠ v := fun f => (Nat.lt_irrefl _ (f ▸ lt : t v < t v))
        exact (List.mem_erase_of_ne ne).mpr (cover _ (Nat.le_of_lt lt))
      rw [eq]
      exact (blockMono a b G e (ih _ _ small keep)).trans (high e he)

theorem scan_eq (h : Solved a b G s t) (xs : List V) (all : ∀ u, u ∈ xs)
    {n : Nat} (enough : xs.length ≤ n) : scan a b G n = s := by
  funext v
  exact (scan_le (s := s) (a := a) (b := b) (G := G) (fun u => (h u).2) n v).eq_of_length_le
    (reached h n v xs enough (fun u _ => all u)).length_le

theorem scan_iff (xs : List V) (nodup : xs.Nodup) (all : ∀ u, u ∈ xs)
    (ports : FiniteGraph E) {n : Nat} (enough : xs.length ≤ n) :
    Schedulable D G ↔ ∀ a b, D.dep a b → Valid a b G (scan a b G n) := by
  have fin : FiniteGraph V := ⟨xs,nodup,all⟩
  constructor
  · intro ok a b dep
    obtain ⟨s,t,h⟩ := (Cyclic.schedule_iff fin ports).mp ok a b dep
    rw [scan_eq h xs all enough]
    exact fun u => (h u).2
  · exact fun checks => (valid_iff fin ports).mpr (fun a b dep => ⟨_,checks a b dep⟩)

end TLCA12.Offset.Cyclic
