import FrontierResearch.Lowering.SelfEarly

/-! An actual three-round path suffices. No chosen expansion or
context, and no input or source typing, is an assumption. -/
namespace FrontierResearch.Lowering.SelfTyping
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (Ends)
open SelfSteps (Three)
open SelfEarly (Early)
open SelfClient (Eligible)

theorem early (d : Develop m u) (nu : redexes u = 0) : Early b m :=
  ⟨u,u,d,.refl _,nu,fun _ ne => ne⟩

theorem eligible (used : 0 < occurrences 0 b)
    (test : NestDepth.Finishes b (.lam b) (j+1)) : Eligible b := by
  induction j with
  | zero => exact test
  | succ j ih =>
    obtain ⟨w,d,nw⟩ := test
    obtain ⟨_,dev,nu,_⟩ := BatchAdvance.recover
      (v := NestPath.expand b (j+1) (.lam b)) used d nw
    exact ih ⟨_,dev,nu⟩

private theorem checked (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Early b a.2) (prep : SelfPath.Prepared b xs) :
    ∃ n, freeWidth (.lam b) ≤ n+1 ∧
      ∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1 := by
  have widths : ∃ n, ∀ a ∈ xs, freeWidth a.2 ≤ n := by
    clear ok prep
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨n,bound⟩ := ih
      refine ⟨max (freeWidth a.2) n,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|tail
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (bound x tail) (Nat.le_max_right ..)
  obtain ⟨n,bound⟩ := widths
  refine ⟨freeWidth (.lam b) + n,by omega,?_⟩
  rintro ⟨k,m⟩ ha
  obtain ⟨pos,h⟩ := ok (k,m) ha
  have size := bound (k,m) ha
  refine ⟨pos,?_,by omega⟩
  cases k with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ j => exact (SelfEarly.iff_early nf used (k := j) (prep _ ha)).mpr h

private theorem done (h : F1.HasType [] (context n) m bottom) : F1.Typable m := by
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  exact ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,h⟩

theorem ordinary (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Early b a.2)
    (path : Three (NestPath.program b xs)) : F1.Typable (NestPath.program b xs) := by
  have prep : SelfPath.Prepared b xs := by
    by_cases ne : xs = []
    · subst xs; intro a h; contradiction
    · exact (SelfPath.ordinary nf used (fun a ha => (ok a ha).1) ne).mp path
  obtain ⟨n,size,tests⟩ := checked nf used ok prep
  obtain ⟨_,h⟩ := Mix.own_tests nf used
  exact done (h xs n size tests).2.2.1

/-- The path alone supplies the self-test, even without external inputs. -/
theorem nested (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Early b a.2)
    (path : Three (SelfClient.nested b xs k)) :
    F1.Typable (SelfClient.nested b xs k) := by
  obtain ⟨prep,finish⟩ := (SelfPath.nested nf used).mp path
  obtain ⟨n,size,tests⟩ := checked nf used ok prep
  obtain ⟨_,_,h⟩ := SelfClient.all_depths nf used (eligible used finish)
  exact done ((h xs n size tests).2 k).2

end FrontierResearch.Lowering.SelfTyping
