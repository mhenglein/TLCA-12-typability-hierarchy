import TLCA12.LiftSiteGraph

/-! Independent parameter lists for the finitely many colors. Each
list can be instantiated by a different substitution in a single step. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme Palette Network

variable {K L Z : List Kind} {C : Type} {i : Nat}

def appendSub : {K : List Kind} → KSub K Z → KSub L Z → KSub (K ++ L) Z
  | [], _, g => g
  | _ :: _, f, g => fun ⦃_⦄ x => match x with
    | .top => f .top
    | .old y => appendSub (fun ⦃_⦄ u => f (.old u)) g y

theorem appendFits {f : KSub K Z} {g : KSub L Z}
    (hf : KSub.Fits i f) (hg : KSub.Fits i g) : KSub.Fits i (appendSub f g) := by
  induction K with
  | nil => exact hg
  | cons _ _ ih =>
    intro k x h
    cases x with
    | top => exact hf .top h
    | old y => exact ih (f := fun ⦃_⦄ u => f (.old u)) (fun ⦃_⦄ u hu => hf _ hu) y h

theorem appendLeft {j : Kind} (f : KSub K Z) (g : KSub L Z) (x : KVar K j) :
    appendSub f g (localRen K L x) = f x := by
  induction x with
  | top => rfl
  | old _ ih => exact ih (fun ⦃_⦄ u => f (.old u))

theorem appendRight {j : Kind} (f : KSub K Z) (g : KSub L Z) (x : KVar L j) :
    appendSub f g (outerRen K L x) = g x := by
  induction K with
  | nil => rfl
  | cons _ _ ih => exact ih (fun ⦃_⦄ u => f (.old u))

structure Copies (i : Nat) (C : Type) (K L : List Kind) where
  bounded : Bounded i L
  put : C → KRen K L
  split : ∀ {Z : List Kind} (f : C → KSub K Z), (∀ c, KSub.Fits i (f c)) →
    ∃ s : KSub L Z, KSub.Fits i s ∧ ∀ c ⦃j⦄ (x : KVar K j), s (put c x) = f c x

theorem copies (b : Bounded i K) (fin : FiniteGraph C) :
    ∃ L, Nonempty (Copies i C K L) := by
  classical
  obtain ⟨cs,nd,cover⟩ := fin
  have aux (ys : List C) :
      ∃ (L : List Kind) (put : ∀ c ∈ ys, KRen K L), Bounded i L ∧
        ∀ {Z : List Kind} (f : C → KSub K Z), (∀ c, KSub.Fits i (f c)) →
        ∃ s : KSub L Z, KSub.Fits i s ∧ ∀ c (h : c ∈ ys) ⦃j⦄ (x : KVar K j),
          s (put c h x) = f c x := by
    induction ys with
    | nil =>
      refine ⟨[],fun _ h => (List.not_mem_nil h).elim,by simp [Bounded],?_⟩
      intro Z f _
      exact ⟨(fun ⦃_⦄ x => nomatch x),(by intro _ x; cases x),by simp⟩
    | cons c ys ih =>
      obtain ⟨L,a,bl,step⟩ := ih
      let r : ∀ d ∈ c :: ys, KRen K (K ++ L) := fun d h =>
        if e : d = c then localRen K L else
          fun ⦃_⦄ x => outerRen K L (a d ((List.mem_cons.mp h).resolve_left e) x)
      refine ⟨K ++ L,r,fun j h => (List.mem_append.mp h).elim (b _) (bl _),?_⟩
      intro Z f fit
      obtain ⟨s,hs,eq⟩ := step f fit
      refine ⟨appendSub (f c) s,appendFits (fit c) hs,?_⟩
      intro d h j x
      by_cases e : d = c
      · subst d
        simpa only [r,dite_eq_left rfl] using appendLeft (f c) s x
      · simp only [r,dite_eq_right e,appendRight,eq]
  obtain ⟨L,put,ok,hs⟩ := aux cs
  refine ⟨L,⟨ok,fun c => put c (cover c),?_⟩⟩
  intro Z f fit
  obtain ⟨s,h,g⟩ := hs f fit
  exact ⟨s,h,fun c => g c (cover c)⟩

end TLCA12.Offset.LiftSite
