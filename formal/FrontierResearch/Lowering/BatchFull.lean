import FrontierResearch.Lowering.Batch
import FrontierResearch.Lowering.BatchAdvance
import FrontierResearch.Lowering.BatchVisible

/-! One declaration from the operator alone, even when each original
input gets a parallel development before the last round of calls. -/
namespace FrontierResearch.Lowering.BatchFull
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Serves)
open Batch (Offers program)
open CriticalPositiveCall (declaration result)
open UniformArrowOperand (calls)
open RoundPairTyping (Scheme Result fresh extendTypes)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- V may still contain redexes, including inside its body. -/
def Ready (b m : Term) :=
  ∃ V w, Develop m V ∧ Develop (inst b V) w ∧ redexes w = 0

private theorem neutral (typed : F1.HasType [] (context n) m bottom)
    (noLam : ∀ c, W ≠ .lam c) : Offers n m W := by
  have eq : declaration W = bottom := by
    cases W with
    | lam c => exact (noLam c rfl).elim
    | app | var => rfl
  have idTy : F1.HasType [] (context n) m (.all .star (.arr (.var 0) (.var 0))) :=
    .inst typed (.all (.arr (.var rfl) (.var rfl)))
  have mono : F1.HasType [] (context n) m (.arr bottom bottom) :=
    .inst typed (.arr kb kb)
  exact ⟨⟨_,mono⟩,fun _ => ⟨_,idTy⟩,fun _ => eq.symm ▸ typed,
    fun _ => mono,fun _ _ => idTy⟩

private theorem passive_result (h : Result (fresh (fun _ => bottom)) c r)
    (no : ¬ Returns (.lam c)) :
    r = result (.var 0) c ∧ instantiate r bottom = bottom := by
  cases c with
  | lam => exact (no trivial).elim
  | app =>
    rw [show r = bottom from h]
    exact ⟨rfl,rfl⟩
  | var i =>
    cases i with
    | zero =>
      rw [show r = .var 0 from h]
      exact ⟨rfl,rfl⟩
    | succ =>
      rw [show r = bottom from h]
      exact ⟨rfl,rfl⟩

private theorem active_result (h : Result (extendTypes bottom (fun _ => bottom)) c r)
    (no : ¬ Returns (.lam c)) : r = bottom ∧ result bottom c = bottom := by
  cases c with
  | lam => exact (no trivial).elim
  | app => exact ⟨h,rfl⟩
  | var i => cases i <;> exact ⟨h,rfl⟩

/-- When the supplier exposes a lambda at the end of the first round,
C208 controls its original type. In the identity case the independent
projection argument gives the additional type needed by the selection. -/
private theorem visible_input (first : Develop m (.lam b)) (last : Develop b c)
    (nf : redexes c = 0) (width : freeWidth m ≤ n)
    (test : Active (.lam c) ↔ calls 0 c = true) : Offers n m (.lam c) := by
  obtain ⟨p,typed,fit⟩ := RoundPair.at_input first (.lam last) nf width
  have scheme := fit.2 b c rfl rfl
  unfold Scheme at scheme
  cases hc : calls 0 c with
  | false =>
    have pass : ¬ Active (.lam c) := fun hit => by simpa [hc] using test.mp hit
    have ok : redexes (inst c Term.identity) = 0 := Decidable.byContradiction pass
    rw [if_neg (by simp [hc])] at scheme
    obtain ⟨r,rfl,h⟩ := scheme
    refine ⟨⟨_,.inst typed kb⟩,fun _ => ⟨_,typed⟩,?_,?_,?_⟩
    · intro no
      rw [declaration,if_pos ok,← (passive_result h no).1]
      exact typed
    · intro no
      have call : F1.HasType [] (context n) m (.arr bottom (instantiate r bottom)) :=
        .inst typed kb
      rwa [(passive_result h no).2] at call
    · intro no _
      exact RoundPair.identity_input first last nf hc (by rintro a rfl; exact no trivial) width
  | true =>
    have active := test.mpr hc
    have hit : redexes (inst c Term.identity) ≠ 0 := active
    rw [if_pos hc] at scheme
    obtain ⟨r,rfl,h⟩ := scheme
    have decl : ¬ Returns (.lam c) → declaration (.lam c) = .arr bottom bottom := by
      intro no
      rw [declaration,if_neg hit,(active_result h no).2]
    have mono : ¬ Returns (.lam c) → F1.HasType [] (context n) m (.arr bottom bottom) :=
      fun no => (active_result h no).1 ▸ typed
    refine ⟨⟨_,typed⟩,fun pass => (pass active).elim,?_,mono,fun no ne => (ne (decl no)).elim⟩
    intro no
    rw [decl no]
    exact mono no

private theorem supplies (nf : redexes b = 0) (act : Active (.lam b))
    (first : Develop m V) (step : Develop V W) (nw : redexes W = 0)
    (last : Develop (inst b V) w) (endNF : redexes w = 0) (sz : freeWidth m ≤ n) :
    Offers n m W := by
  obtain ⟨p,typed,fit⟩ := RoundPair.at_input first step nw sz
  cases W with
  | var | app =>
    have eq : p = bottom := fit.1
    exact neutral (eq ▸ typed) (by simp)
  | lam c =>
    obtain ⟨a,rfl⟩ := BatchVisible.visible nf act step nw last endNF ⟨c,rfl⟩
    cases step with
    | lam h =>
      exact visible_input first h nw sz (BatchVisible.active_test nw)

/-- One closed declaration chosen before any list. Intermediate inputs
need not be normal, and the initial program keeps the literal syntax m. -/
theorem uniform (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ m n, Ready b m → freeWidth m ≤ n → Serves n p m := by
  by_cases test : redexes (inst b Term.identity) = 0
  · -- The parameter is never called. Its type may be chosen independently.
    refine ⟨declaration (.lam b),fun _ width =>
      CriticalPositiveCall.declaration_type nf width,?_⟩
    intro m n ready width
    obtain ⟨V,w,first,last,endNF⟩ := ready
    obtain ⟨W,next,nw,_⟩ := BatchAdvance.recover used last endNF
    obtain ⟨q,arg⟩ := CriticalHead.common_context (RoundPair.typable first next nw) width
    rw [declaration,if_pos test]
    intro f fn
    exact ⟨_,.app (.inst fn (F1.Boundary.typing_is_proper arg))
      (SubjectPreservation.typing_weaken_head arg _)⟩
  · -- The normal image W selects the input tests. The original m
    -- must actually supply all the types selected from W.
    obtain ⟨p,op,serve⟩ := Batch.select nf
    refine ⟨p,op,?_⟩
    intro m n ready width
    obtain ⟨V,w,first,last,endNF⟩ := ready
    obtain ⟨W,next,nw,same⟩ := BatchAdvance.recover used last endNF
    have eligible : BatchSpec.Ready b W := ⟨nw,w,same,endNF⟩
    intro f fn
    exact serve W n m eligible (supplies nf test first next nw last endNF width) fn

open RoundPairSelf (body)

/-- The two typings exhibit the same declaration in the supplier and client. -/
theorem shared (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, ∀ (vs : List Term) (k : Nat), freeWidth (.lam b) ≤ k+1 →
      (∀ v ∈ vs, Ready b v ∧ freeWidth v ≤ k+1) →
      F1.HasType [] (context (k+1)) (.lam b) p ∧
        F1.HasType [] (p :: context (k+1)) (body vs) bottom := by
  obtain ⟨p,op,calls⟩ := uniform nf used
  refine ⟨p,?_⟩
  intro vs k size ready
  have supplier := op _ size
  refine ⟨supplier,?_⟩
  induction vs with
  | nil => exact .var rfl kb
  | cons v vs ih =>
    have prior := ih (fun u h => ready u (by simp [h]))
    obtain ⟨fit,scope⟩ := ready v (by simp)
    obtain ⟨t,h⟩ := calls v _ fit scope (f := .var 0)
      (.var rfl (F1.Boundary.typing_is_proper supplier))
    exact .app (.inst prior (.arr (F1.Boundary.typing_is_proper h) kb)) h

theorem at_bottom (nf : redexes b = 0) (used : 0 < occurrences 0 b) (vs : List Term)
    (size : freeWidth (.lam b) ≤ k+1) (ready : ∀ v ∈ vs, Ready b v ∧ freeWidth v ≤ k+1) :
    F1.HasType [] (context (k+1)) (program b vs) bottom := by
  obtain ⟨p,h⟩ := shared nf used
  obtain ⟨op,client⟩ := h vs k size ready
  exact .app (.lam (F1.Boundary.typing_is_proper op) client) op

theorem typable (nf : redexes b = 0) (used : 0 < occurrences 0 b) (vs : List Term)
    (ready : ∀ v ∈ vs, Ready b v) :
    F1.Typable (program b vs) := by
  let k := freeWidth (.lam b) + (vs.map freeWidth).sum
  have bound : ∀ v ∈ vs, freeWidth v ≤ (vs.map freeWidth).sum := by
    intro v h
    have aux : ∀ xs : List Nat, freeWidth v ∈ xs → freeWidth v ≤ xs.sum := by
      intro xs mem
      induction xs with
      | nil => contradiction
      | cons a xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp mem with eq | tail
        · omega
        · have := ih tail
          omega
    exact aux _ (List.mem_map_of_mem h)
  have typed := at_bottom (k := k) nf used vs (by unfold k; omega)
    (fun v hm => ⟨ready v hm,by have := bound v hm; unfold k; omega⟩)
  exact ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,typed⟩

private theorem rounds (used : 0 < occurrences 0 b) (vs : List Term)
    (ready : ∀ v ∈ vs, Ready b v) :
    ∃ n w, Develop (inst (body vs) (.lam b)) n ∧ Develop n w ∧
      redexes w = 0 ∧ ∀ c, w ≠ .lam c := by
  induction vs with
  | nil => exact ⟨.var 0,.var 0,.var _,.var _,rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨f,g,first,last,nf,ne⟩ := ih (fun u hu => ready u (by simp [hu]))
    obtain ⟨V,w,prepare,finish,nw⟩ := ready v (by simp)
    have unshift : inst (rename Nat.succ v) (.lam b) = v := by
      simp only [inst,TermCandidates.subst_rename]
      exact (VariableSpine.subst_vars v id).trans (rename_id _)
    change ∃ n w, Develop (.app (inst (body vs) (.lam b))
        (.app (.lam b) (inst (rename Nat.succ v) (.lam b)))) n ∧ _
    rw [unshift]
    refine ⟨_,_,.app first (.beta (.refl b) prepare used),.app last finish,?_,by simp⟩
    cases g with
    | lam c => exact (ne c rfl).elim
    | app | var => unfold redexes; rw [nf,nw]; rfl

/-- During the middle round each application can also develop its input. -/
theorem three (used : 0 < occurrences 0 b) (ne : vs ≠ []) (ready : ∀ v ∈ vs, Ready b v) :
    ∃ m n w, Develop (program b vs) m ∧ Develop m n ∧ Develop n w ∧ redexes w = 0 := by
  obtain ⟨n,w,l,r,nf,_⟩ := rounds used vs ready
  have outer : 0 < occurrences 0 (body vs) := by
    cases vs with
    | nil => contradiction
    | cons => simp [body,occurrences]; omega
  exact ⟨_,n,w,.beta (.refl _) (.refl _) outer,l,r,nf⟩

end FrontierResearch.Lowering.BatchFull
