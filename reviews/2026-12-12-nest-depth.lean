import FrontierResearch.Lowering.NestClosure

namespace NestDepthReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (Ends expand body program)
open NestSpec (Pair)
open NestDepth

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev twice := Term.app x (.app x y)
private abbrev twoArgs := Term.app (.app x y) y
private abbrev pack := Term.lam (.app x y)
private abbrev raw := Term.app I D

private theorem tested (h : (normalDevelopment (expand b j m)).isSome = true) :
    Finishes b m j := by
  cases e : normalDevelopment (expand b j m) with
  | none => simp [e] at h
  | some w => exact ⟨w,normalDevelopment_iff.mp e⟩

-- A literal one-call exception. The root really is a direct use of x,
-- and substituting L for x exposes a lambda only after the round.
example : Finishes twice L 1 := tested (by decide)
example : ¬ Finishes twice L 2 := by
  rintro ⟨w,h,nf⟩
  have bad : normalDevelopment (expand twice 2 L) = none := by decide
  rw [normalDevelopment_iff.mpr ⟨h,nf⟩] at bad
  contradiction

theorem all_double (j : Nat) : Finishes twice D (j+1) :=
  (two_iff_all (b := twice) (by decide) (by decide)
    (.inr (by intro c eq; contradiction))).mp (tested (by decide)) j

-- The lambda body λy.y x passes x as data. There is no restriction
-- on the shape of the normal endpoint of its first call.
theorem all_pack (j : Nat) : Finishes pack L (j+1) :=
  one_all (by decide) (.inl rfl) (tested (by decide)) j

-- The receiver z is also the free variable of U = λx.(x z) z.
-- Closing over z gives a closed term, even with the raw input I Δ.
private abbrev client (j : Nat) := [(1,I),(j+1,raw)]
private theorem tick : Develop raw D := .beta (.refl x) (.refl D) (by decide)

theorem closed (j : Nat) :
    F1.HasType [] [] (.lam (program twoArgs (client j))) (.arr bottom bottom) ∧
    (∃ a c w, Develop (program twoArgs (client j)) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0) := by
  have simple : Simple twoArgs := .inr ⟨_,_,rfl,by simp [x]⟩
  obtain ⟨p,h⟩ := one_client (by decide) (by decide) simple
  obtain ⟨_,_,typed,path⟩ := h (client j) 0 (by decide) (by
    intro a ha
    simp only [client,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · obtain ⟨w,step,nw⟩ := tested (b := twoArgs) (j := 1) (m := I) (by decide)
      exact ⟨by decide,⟨I,w,.refl I,step,nw⟩,by decide⟩
    · obtain ⟨w,step,nw⟩ := tested (b := twoArgs) (j := 1) (m := D) (by decide)
      exact ⟨Nat.succ_pos _,⟨D,w,tick,step,nw⟩,by change freeWidth raw ≤ 1; decide⟩)
  exact ⟨.lam (.all (.var rfl)) typed,path (by simp [client])⟩

example (j : Nat) : freeWidth (.lam (program twoArgs (client j))) = 0 := by
  have arg (k : Nat) : freeWidth (NestSpec.chain x k (rename Nat.succ raw)) ≤ 1 := by
    induction k with
    | zero => decide
    | succ k ih => exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩
  have part := arg (j+1)
  simp only [program,body,freeWidth,
    show freeWidth (NestSpec.chain (.var 0) 1 (rename Nat.succ I)) = 1 by decide]
  unfold x at part
  omega

-- An active lambda body. Take Δ, then successive calls double the tree height.
private abbrev iter := Term.lam (.app y (.app y x))
private abbrev dup (a : Term) := Term.app a a
private abbrev spread := Term.lam (dup (dup x))
private abbrev again := Term.lam (dup (dup (dup (dup x))))

theorem inhabited : Pair iter D spread ∧ (∃ w, Pair iter spread w) ∧ Finishes iter D 3 := by
  have first : Develop (inst iter D) spread :=
    (normalDevelopment_iff.mp (show normalDevelopment (inst iter D) = some spread by decide)).1
  obtain ⟨middle,nw⟩ := normalDevelopment_iff.mp
    (show normalDevelopment (inst iter spread) = some again by decide)
  obtain ⟨z,last,nz⟩ := tested (b := iter) (m := again) (j := 1) (by decide)
  have nw1 : redexes spread = 0 := by decide
  have left : Pair iter D spread := ⟨by decide,first,nw1,again,middle,nw⟩
  have right : Pair iter spread again := ⟨nw1,middle,nw,z,last,nz⟩
  exact ⟨left,⟨again,right⟩,NestClosure.all_depths (by decide) (by decide) D (realize left) 2⟩

-- If the lambda returned by the first call discards its parameter,
-- the second call cannot contract it in the non-erasing relation.
private abbrev ignores := Term.lam (.app y (.var 2))
example : Finishes ignores I 1 := tested (by decide)
example : ¬ Finishes ignores I 2 := by
  rintro ⟨w,step,nw⟩
  have bad : normalDevelopment (expand ignores 2 I) = none := by decide
  rw [normalDevelopment_iff.mpr ⟨step,nw⟩] at bad
  contradiction

-- An unfinished first image, then arbitrary depths for a body that calls
-- its parameter under a lambda. Only a two-call test is supplied.
private abbrev wait := Term.app I
private abbrev mid := Term.lam (wait (.app x x))
private abbrev source := wait mid
private abbrev depths (j : Nat) := [(j+1,source),(1,I)]

example : 0 < redexes source ∧ 0 < redexes mid := by decide

private theorem pair_test : Ends iter 2 source := by
  obtain ⟨w,d,n⟩ := tested (b := iter) (j := 2) (m := mid) (by decide)
  exact ⟨mid,w,.beta (.refl x) (.refl mid) (by decide),d,n⟩

theorem fixed_input : ∃ V, Develop source V ∧ ∀ j, Finishes iter V (j+1) :=
  (NestClosure.fixed_witness (by decide) (by decide)).mp pair_test

theorem all_lists : ∃ p, F1.HasType [] (context 1) (.lam iter) p ∧
    F1.HasType [] (context 5) (.lam iter) p ∧
    ∀ j, F1.HasType [] (p :: context 1) (body (depths j)) bottom ∧
      F1.HasType [] [] (.lam (program iter (depths j))) (.arr bottom bottom) ∧
      ∃ a c w, Develop (program iter (depths j)) a ∧ Develop a c ∧
        Develop c w ∧ redexes w = 0 := by
  obtain ⟨p,use⟩ := NestClosure.shared (b := iter) (by decide) (by decide)
  refine ⟨p,(use [] 0 (by decide) (by simp)).1,(use [] 4 (by decide) (by simp)).1,?_⟩
  intro j
  obtain ⟨_,d,typed,path⟩ := use (depths j) 0 (by decide) (by
    intro a h
    simp only [depths,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨Nat.succ_pos _,pair_test,by change freeWidth source ≤ 1; decide⟩
    · obtain ⟨w,last,nw⟩ := tested (b := iter) (j := 2) (m := I) (by decide)
      exact ⟨by decide,⟨I,w,.refl I,last,nw⟩,by decide⟩)
  exact ⟨d,.lam (.all (.var rfl)) typed,path (by simp [depths])⟩

-- Both omitted conditions in NestSufficient.ready_iff matter.
open BatchSpec (Limits Active Returns Once)
private abbrev applied := Term.app (.app x I) y
private abbrev single := Term.app x y
private abbrev constant := Term.lam y
private theorem rejected (bad : normalDevelopment (inst b v) = none) :
    ¬ BatchSpec.Ready b v := by
  rintro ⟨_,w,h,nw⟩
  rw [normalDevelopment_complete h nw] at bad
  contradiction

example : redexes applied = 0 ∧ redexes I = 0 ∧ 0 < occurrences 0 x := by decide
example : Limits I 0 applied := by
  simp [Limits,Active,Returns,Once,I,Term.identity,inst,subst,one,redexes,x,y]
example : ¬ BatchSpec.Ready applied I := rejected (by decide)
example : redexes single = 0 ∧ redexes constant = 0 ∧ y ≠ x ∧ occurrences 0 y = 0 := by decide
example : Limits constant 0 single := by simp [Limits,Active,Returns,Once]
example : ¬ BatchSpec.Ready single constant := rejected (by decide)
example : BatchSpec.Ready single D := by
  apply NestSufficient.sufficient (a := .app x x) (by decide) (by decide) (by decide) (by decide)
  simp [Limits,Returns,Once,x,y]

#print axioms NestSufficient.ready_iff
#print axioms NestClosure.activity
#print axioms NestClosure.two_iff_all
#print axioms fixed_input
#print axioms all_lists
#print axioms NestClosure.shared
#print axioms NestClosure.advance
#print axioms NestClosure.all_depths
#print axioms NestClosure.fixed_witness
#print axioms propagate
#print axioms two_iff_good
#print axioms two_iff_all
#print axioms one_all
#print axioms two_client
#print axioms one_client
#print axioms own_tests
#print axioms all_double
#print axioms all_pack
#print axioms closed
#print axioms next_iff
#print axioms realize
#print axioms lambda_iff
#print axioms criterion
#print axioms inhabited
end NestDepthReview
