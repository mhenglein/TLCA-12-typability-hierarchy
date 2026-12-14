import TLCA12.WalkCertSpray

/-! Move the cumulative cost of a ray onto separate branches.
The maximum through each level, hence every admissible order, stays
unchanged. Every individual directed infinite path eventually pays
only the base cost. -/
namespace TLCA12.Offset.Pattern.Layered.Branches
open FomegaCollapse WalkRay
variable {r : Nat}

inductive Step (D : Nat → Nat) (c : Nat) : Nat × Nat → Nat → Nat × Nat → Prop
  | main (n : Nat) : Step D c (n,0) c (n+1,0)
  | leave (n : Nat) : Step D c (n,0) (c + total D (n+1)) (n,1)
  | more (n t : Nat) : Step D c (n,t+1) c (n,t+2)

variable (D : Nat → Nat) (c : Nat)

def net : Net (Nat × Nat) where
  root := (0,0)
  level x := x.1 + x.2
  edge := Step D c
  start := rfl
  next := by intro x d y e; cases e <;> simp <;> omega
  reach := by
    rintro ⟨n,t⟩
    have mainPath : ∃ i, Path (Step D c) (0,0) (n,0) i := by
      induction n with
      | zero => exact ⟨_,.start⟩
      | succ n ih =>
        obtain ⟨_,p⟩ := ih
        exact ⟨_,.step p (.main n)⟩
    cases t with
    | zero => exact mainPath
    | succ t =>
      induction t with
      | zero =>
        obtain ⟨_,p⟩ := mainPath
        exact ⟨_,.step p (.leave n)⟩
      | succ t ih =>
        obtain ⟨_,p⟩ := ih
        exact ⟨_,.step p (.more n t)⟩

def heightAt (x : Nat × Nat) :=
  c*(x.1+x.2) + if x.2 = 0 then 0 else total D (x.1+1)

def rate (n : Nat) := c + D n

theorem potential : Potential (net D c) (heightAt D c) where
  root := rfl
  step := by
    intro x d y e
    change Step D c x d y at e
    cases e <;> simp [heightAt,Nat.mul_add,Nat.mul_succ] <;> omega

theorem amounts (n) : total (rate D c) n = c*n + total D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih,rate,Nat.mul_succ,show total D (n+1) = total D n + D n from rfl]
    omega

theorem maximum : Envelope (net D c) (heightAt D c) (rate D c) := by
  intro n
  rw [amounts]
  constructor
  · rintro ⟨x,y⟩ e
    change x+y ≤ n at e
    have := Nat.mul_le_mul_left c e
    simp only [heightAt]
    split
    · omega
    · have := total_mono (D := D) (show x+1 ≤ n by omega)
      omega
  · cases n with
    | zero => exact ⟨(0,0),Nat.le_refl _,rfl⟩
    | succ n => exact ⟨(n,1),Nat.le_refl _,rfl⟩

theorem powers : Grid (net D c).expand :=
  grid_iff.mpr ⟨_,potential D c,fun n => ⟨_,(maximum D c n).1⟩⟩

theorem transfer : (net D c).expand.Solution r ↔ (graph (rate D c)).Solution r :=
  reduction (potential D c) (maximum D c)

theorem simulate (h : ∀ n, c ≤ D n) :
    Tiny (net (fun n => D n - c) c).expand r ↔ Judgements D r := by
  have eq : rate (fun n => D n - c) c = D := funext fun n => Nat.add_sub_of_le (h n)
  exact (judgement_iff (r := r) (potential _ c) (maximum _ c)).trans (by rw [eq])

theorem eventually (X : Nat → Nat × Nat) (d : Nat → Nat)
    (e : ∀ n, (net D c).edge (X n) (d n) (X (n+1))) : ∃ N, ∀ n ≥ N, d n = c := by
  change ∀ n, Step D c (X n) (d n) (X (n+1)) at e
  by_cases hit : ∃ n, 0 < (X n).2
  · obtain ⟨n,h⟩ := hit
    have onward (m) (l : n ≤ m) : 0 < (X m).2 := by
      induction l with
      | refl => exact h
      | @step m _ ih =>
        have aux {x y d} (e : Step D c x d y) (z : 0 < x.2) : 0 < y.2 := by
          cases e <;> simp_all
        exact aux (e m) ih
    refine ⟨n,fun m l => ?_⟩
    have aux {x y d} (e : Step D c x d y) (z : 0 < x.2) : d = c := by cases e <;> simp_all
    exact aux (e m) (onward m l)
  · refine ⟨0,fun m _ => ?_⟩
    have aux {x y d} (e : Step D c x d y) (z : ¬0 < y.2) : d = c := by cases e <;> simp_all
    exact aux (e m) (fun h => hit ⟨_,h⟩)

theorem paths (X : Nat → Nat × Nat) (d : Nat → Nat)
    (e : ∀ n, (net D c).edge (X n) (d n) (X (n+1))) : Judgements d 0 := by
  obtain ⟨N,f⟩ := eventually D c X d e
  refine zero_judgements.mpr ⟨total d N,c,fun n => ?_⟩
  rw [Spine.tower_zero]
  by_cases l : n ≤ N
  · exact Nat.le_trans (total_mono l) (Nat.le_add_right ..)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,f n (by omega),Nat.mul_succ]
    by_cases b : n ≤ N
    · have := total_mono (D := d) b
      omega
    · have := ih b
      omega

theorem dominates {q} (u : Growth (rate D c) q) : Growth D q := by
  obtain ⟨a,b,f⟩ := u
  exact ⟨a,b,fun n => Nat.le_trans (by rw [amounts]; omega) (f n)⟩

theorem fails (r : Nat) : ¬Tiny (net diagonal 1).expand r := by
  intro u
  have e := (transfer diagonal 1).mp (tiny_iff.mp u)
  obtain ⟨n,f⟩ := (dominates diagonal 1 (graph_iff.mp e).growth).eventually
  exact Nat.lt_irrefl _ (f n (Nat.le_refl _))

theorem hard (R : Nat → Nat → Bool) (r : Nat) :
    Tiny (net (blocks R) 1).expand r ↔ ∃ k, ∀ j, R k j = true := by
  rw [tiny_iff,transfer]
  refine ⟨fun u => finds (dominates _ _ (graph_iff.mp u).growth),fun h => ?_⟩
  apply Graph.Solution.raise _ (Nat.zero_le r)
  obtain ⟨a,b,f⟩ := eventually_linear (stable h)
  refine zero_iff.mpr ⟨a,b+1,fun n => ?_⟩
  have g := f n
  rw [Spine.tower_zero] at g
  rw [amounts,Spine.tower_zero,Nat.one_mul,Nat.succ_mul b n]
  omega

end TLCA12.Offset.Pattern.Layered.Branches
