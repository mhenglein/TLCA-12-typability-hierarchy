import FrontierResearch.Lowering.SelfTyping

/-!
From formal/ run
  lake build FrontierResearch.Lowering.SelfTyping
  lake env lean -t 0 ../reviews/2026-12-12-self.lean

Read back the quantifiers and distinguish typing, the path and
the particular schedule. No Fω premise or prescribed width.
-/
namespace SelfReadback
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (expand Ends)
open SelfClient (Eligible nestedBody nested)
open SelfSteps (Three)

theorem literal (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (test : ∃ w, Develop (inst b (.lam b)) w ∧ redexes w = 0) :
    ∃ p, (∀ {g f}, F1.HasType [] g f p → ∀ k, ∃ t,
      F1.HasType [] g (NestSpec.chain f (k+1) f) t) ∧
      ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
        (∀ a ∈ xs, 0 < a.1 ∧
          (∃ V w, Develop a.2 V ∧ Develop (expand b a.1 V) w ∧ redexes w = 0) ∧
          freeWidth a.2 ≤ n+1) →
        F1.HasType [] (context (n+1)) (.lam b) p ∧
        ∀ k, F1.HasType [] (p :: context (n+1)) (nestedBody xs k) bottom ∧
          F1.HasType [] (context (n+1)) (.app (.lam (nestedBody xs k)) (.lam b)) bottom :=
  SelfClient.all_depths nf used test

private abbrev x := Term.var 0
private abbrev h := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x h))
private abbrev B := Term.app x (.app x h)
private abbrev xs := [(2,D),(1,L)]

private theorem test (h : (normalDevelopment (expand b k v)).isSome = true) :
    NestDepth.Finishes b v k := by
  cases e : normalDevelopment (expand b k v) with
  | none => simp [e] at h
  | some w => exact ⟨w,normalDevelopment_iff.mp e⟩

private theorem self : Eligible B := test (b := B) (v := .lam B) (k := 1) (by decide)

example : BatchSpec.Limits (.lam B) 0 B :=
  (SelfClient.eligible_iff rfl (by decide)).mp self

example : nestedBody xs 1 =
    .app (.app (.app h (.app x L)) (.app x (.app x D))) (.app x (.app x x)) := rfl

private theorem external : ∀ a ∈ xs, 0 < a.1 ∧ Ends B a.1 a.2 ∧ freeWidth a.2 ≤ 1 := by
  intro a ha
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl
  · obtain ⟨w,last,nw⟩ := test (b := B) (v := D) (k := 2) (by decide)
    exact ⟨by decide,⟨D,w,.refl _,last,nw⟩,by decide⟩
  · obtain ⟨w,last,nw⟩ := test (b := B) (v := L) (k := 1) (by decide)
    exact ⟨by decide,⟨L,w,.refl _,last,nw⟩,by decide⟩

theorem mixed :
    (∃ p, F1.HasType [] (context 1) (.lam B) p ∧ ∀ k,
      F1.HasType [] (p :: context 1) (nestedBody xs k) bottom) ∧
    Three (nested B xs 0) ∧ F1.Typable (nested B xs 1) := by
  obtain ⟨p,_,all⟩ := literal (b := B) rfl (by decide) self
  obtain ⟨h,calls⟩ := all xs 0 (by decide) external
  obtain ⟨_,_,one⟩ := SelfClient.own_tests (b := B) rfl (by decide) self
  refine ⟨⟨p,h,fun k => (calls k).1⟩,(one xs 0 (by decide) external).2.2.2,?_⟩
  apply SelfTyping.nested rfl (by decide)
  · intro a ha
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact ⟨by decide,SelfTyping.early (.refl _) rfl⟩
  · exact SelfClient.nested_three (by decide) (test (by decide)) (fun a ha => (external a ha).2.1)

-- λx.λy.x h. After the first call, a newly used function discards its argument.
private abbrev drop := Term.lam (.app h (.var 2))

theorem boundary : Three (nested drop [] 0) ∧
    F1.Typable (nested drop [] 1) ∧ ¬ Three (nested drop [] 1) := by
  have ok : Eligible drop := test (b := drop) (v := .lam drop) (k := 1) (by decide)
  obtain ⟨_,_,all⟩ := literal (b := drop) rfl (by decide) ok
  have typed := ((all [] 0 (by decide) (by simp)).2 1).2
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  refine ⟨SelfClient.nested_three (by decide) ok (by simp),
    ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,typed⟩,?_⟩
  intro path
  obtain ⟨w,d,nw⟩ := ((SelfPath.nested rfl (by decide)).mp path).2
  have none : normalDevelopment (expand drop 2 (.lam drop)) = .none := by decide
  rw [normalDevelopment_iff.mpr ⟨d,nw⟩] at none
  contradiction

-- (I I) I cannot expose its final lambda in the first round.
private abbrev call := Term.app x h
private abbrev ii := Term.app I I
private abbrev late := Term.app ii I
private abbrev client (a : Term) := NestPath.program call [(1,a)]
private theorem ii_step : Develop ii I := .beta (.var _) (.refl _) (by decide)
private theorem accepted : Ends call 1 ii := by
  obtain ⟨w,d,nw⟩ := test (b := call) (v := I) (k := 1) (by decide)
  exact ⟨I,w,ii_step,d,nw⟩

private theorem no_test : ¬ Ends call 1 late := by
  rintro ⟨t,w,first,last,nw⟩
  have tcase : t = late ∨ t = ii := by
    cases first with
    | app fn arg =>
      rw [NestDepth.still (t := I) rfl arg]
      cases fn with
      | app l r =>
        rw [NestDepth.still (t := I) rfl l,NestDepth.still (t := I) rfl r]
        exact .inl rfl
      | beta l r _ =>
        rw [NestDepth.still (t := x) rfl l,NestDepth.still (t := I) rfl r]
        exact .inr rfl
  have no : normalDevelopment (expand call 1 t) = .none := by
    rcases tcase with rfl|rfl <;> decide
  rw [normalDevelopment_iff.mpr ⟨last,nw⟩] at no
  contradiction

theorem late_boundary : SelfSteps.Two late ∧ ¬ SelfEarly.Early call late ∧
    Three (client late) ∧ F1.Typable (client late) := by
  have pre : ∃ a, Develop late a ∧ Ends call 1 a :=
    ⟨ii,.app ii_step (.refl _),accepted⟩
  refine ⟨⟨ii,I,.app ii_step (.refl _),ii_step,rfl⟩,
    fun early => no_test ((SelfEarly.iff_early rfl (by decide) pre).mpr early),?_,?_⟩
  · apply (SelfPath.ordinary (b := call) (xs := [(1,late)]) rfl (by decide)
      (by simp) (by decide)).mpr
    simpa [SelfPath.Prepared] using pre
  · obtain ⟨_,h⟩ := Mix.own_tests (b := call) rfl (by decide)
    have typed := (h [(1,ii)] 0 (by decide) (by simpa using
      (show 0 < 1 ∧ Ends call 1 ii ∧ freeWidth ii ≤ 1 from ⟨by decide,accepted,by decide⟩))).2.2.1
    have linear : LinearExpansion.LinearStep (client late) (client ii) :=
      .left (.lam (.right (.right (.left (.beta x I rfl)))))
    have kb : F1.HasKind [] bottom .star := .all (.var rfl)
    have wf : SubjectPreservation.WellFormed [] (context 1) :=
      fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb
    exact ⟨[],_,_,trivial,wf,PolymorphicExpansion.reverse_step linear typed wf⟩

#print axioms literal
#print axioms mixed
#print axioms boundary
#print axioms late_boundary
#print axioms SelfTyping.ordinary
#print axioms SelfTyping.nested
end SelfReadback
