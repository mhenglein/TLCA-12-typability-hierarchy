import TLCA12.Scheme

/-!
Remove the extra continuation from Xuyang Peng’s normal witnesses.
Use the exact reduction in C270 to keep only the requested calls.
-/
namespace TLCA12.Small
open FomegaCollapse Tm Positive

/-- The two-call base case omits the continuation used by the positive tail. -/
def small : Nat → Tm
  | 0 => .lam (.lam
      (.ap (.ap (.var 1) (seed 0))
        (.ap (.var 1) (Tm.square (.var 0)))))
  | r+1 => .lam (.lam
      (.ap (.ap (.ap (.var 1) (seed (r+1)))
        (.ap (.var 1) (Tm.square (.var 0))))
        (tail (r+1) (.var 0))))

private def checks : Nat → List Scheme.Item
  | 0 => []
  | j+1 => [.test (tail (j+1) (.var 0))]

private theorem reduce (i j : Nat) :
    EndAt i (small j) ↔ Scheme.Solution i
      (.step (seed j) :: .step (Tm.square (.var 0)) :: checks j) := by
  rw [← Scheme.iff_solution]
  cases j with
  | zero => rfl
  | succ j =>
    simp only [small,checks,Scheme.term,Scheme.feed,Scheme.arg,Scheme.send,
      seed_ren,tail_ren]
    rfl

private def assign {k : Kind} (g : Con [k] k) : KSub [k] [k]
  | _, .top => g
  | _, .old y => nomatch y

private theorem assignFits {k : Kind} {g : Con [k] k} {i : Nat} (f : g.Fits i) :
    KSub.Fits i (assign g) := by
  intro _ x _
  cases x with
  | top => exact f
  | old y => cases y

/-- The generic input is L h. The two calls instantiate h separately. -/
theorem positive (j : Nat) : EndAt (j+1) (small j) := by
  let V := [κ (j+1)]
  let h : Con V (κ (j+1)) := .var .top
  let P := L (j+1) h
  have hh : h.Fits (j+1) := by simp [h,Con.Fits]
  have p : P.Fits (j+1) := L_fits (Nat.le_refl _) hh
  have use {m : Tm} {g : Con V (κ (j+1))} (hg : g.Fits (j+1))
      (f : Ranked (j+1) [P] m (L (j+1) g)) : Scheme.Step (j+1) P m := by
    refine ⟨assign g,assignFits hg,?_⟩
    unfold P
    rw [L_sub]
    exact f
  apply (reduce _ _).mpr
  refine ⟨V,P,by simp [V,Scheme.Bounded],p,List.forall_mem_cons.mpr
    ⟨use (initial_fits (Nat.le_refl _) V) (seed_typed (Nat.le_refl _) _),
      List.forall_mem_cons.mpr
        ⟨use (square_fits (Nat.le_refl _) hh) (twice (Nat.le_refl _) hh rfl),?_⟩⟩⟩
  obtain ⟨B,b,_⟩ := tail_typed (Nat.le_refl _) hh
    (Ranked.var (Γ := [P]) (i := 0) rfl p)
  cases j with
  | zero => simp [checks]
  | succ j => exact List.forall_mem_cons.mpr ⟨⟨B,b⟩,by simp⟩

theorem negative (j : Nat) : ¬ EndAt j (small j) := by
  intro h
  obtain ⟨V,P,_,p,f⟩ := (reduce _ _).mp h
  obtain ⟨a,f⟩ := List.forall_mem_cons.mp f
  obtain ⟨b,f⟩ := List.forall_mem_cons.mp f
  obtain ⟨z,hz,start⟩ := a
  obtain ⟨s,hs,step⟩ := b
  have endTest : ∃ C, Ranked j [P] (tail j (.var 0)) C := by
    cases j with
    | zero => exact ⟨P,.var rfl p⟩
    | succ j => exact f _ List.mem_cons_self
  obtain ⟨C,finish⟩ := endTest
  apply Negative.Calls.impossible
    (⟨P,C,s,z,hs,hz,?_,step,finish⟩ : Negative.Calls j V)
  apply Ranked.unrename Nat.succ (Γ := [P])
  · rwa [seed_ren]
  · simp

theorem exact_order (r i : Nat) : EndAt i (small r) ↔ r < i := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun e => negative r (h.mono e))
  · intro e
    exact (positive r).mono e

theorem endomorphism_omega (r : Nat) :
    ∃ (V : List Kind) (A : Con V .star),
      Omega [] (small r) (.arr A A) :=
  (positive r).omega

private theorem tail_nodes_succ (r : Nat) (f : Tm) :
    (tail (r+1) f).nodes = f.nodes + 8*r + 4 := by
  induction r generalizing f with
  | zero => simp [tail, nodes, seed, K]
  | succ r ih =>
    rw [tail, ih]
    simp [nodes, seed, D]
    omega

private theorem ren_nodes (f : Tm) (ρ : Nat → Nat) :
    (f.ren ρ).nodes = f.nodes := by
  induction f generalizing ρ with
  | var => rfl
  | ap f x ihf ihx => simp [Tm.ren, nodes, ihf, ihx]
  | lam f ih => simp [Tm.ren, nodes, ih]

private theorem square_nodes (f : Tm) :
    (Tm.square f).nodes = 2*f.nodes + 4 := by
  simp [Tm.square, nodes, ren_nodes]
  omega

theorem nodes_zero : (small 0).nodes = 16 := by
  rfl

theorem nodes_succ (r : Nat) : (small (r+1)).nodes = 8*(r+1) + 18 := by
  simp [small, nodes, seed, D, square_nodes, tail_nodes_succ]
  omega

theorem node_count (r : Nat) :
    (small r).nodes = match r with
      | 0 => 16
      | j+1 => 8*(j+1) + 18 := by
  cases r with
  | zero => exact nodes_zero
  | succ r => exact nodes_succ r

theorem closed (r : Nat) : (small r).Below 0 := by
  cases r with
  | zero =>
    simp [small, Below, Tm.square, Tm.ren, seed, K]
  | succ r =>
    have hf : Below 2 (.var 0) := by simp [Below]
    have ht := tail_below (n := 2) hf (r+1)
    have hs : Below 2 (seed (r+1)) := by
      simp [seed, D, Below]
    have hq : Below 2 (Tm.square (.var 0)) := by
      simp [Tm.square, Below, Tm.ren]
    simp [small, Below, ht, hs, hq]

theorem normal (r : Nat) : (small r).Normal := by
  cases r with
  | zero =>
    simp [small, Normal, Tm.square, Tm.ren, seed, K]
  | succ r =>
    have hf : Normal (.var 0) := trivial
    have ht := tail_normal (f := (.var 0)) hf (by simp) (r+1)
    have hs : Normal (seed (r+1)) := by
      simp [seed, D, Normal]
    have hq : Normal (Tm.square (.var 0)) := by
      simp [Tm.square, Normal, Tm.ren]
    simp [small, Normal, ht, hs, hq]

theorem orderZero (j : Nat) : ∃ A : Con [] .star, Ranked 0 [] (small j) A :=
  normal_typable (closed j) (normal j)

theorem omega_typable (r : Nat) : OmegaTypable (small r) := by
  obtain ⟨A, hA⟩ := orderZero r
  exact ⟨[], [], A, hA.omega⟩

end TLCA12.Small
