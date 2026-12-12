import FrontierResearch.Lowering.BatchBody
import FrontierResearch.Lowering.BatchShape
import FrontierResearch.Lowering.BatchInput

/-! One closed declaration chosen before any family of inputs. -/
namespace FrontierResearch.Lowering.Batch
open BatchSpec BatchShape BatchBody BatchInput
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open CriticalPositiveCall (declaration declaration_type)
open SubjectPreservation

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev poly := Ty.all .star (.arr (.var 0) bottom)
private abbrev arrow := Ty.arr bottom bottom

/-- When no eligible input returns a lambda, all possible declarations
of non-neutral inputs lie on one chain of increasing demands. -/
private theorem classes (nr : ¬ Returns v) :
    declaration v = bottom ∨ declaration v = arrow ∨
      declaration v = idTy ∨ declaration v = poly := by
  cases v with
  | var | app => exact .inl rfl
  | lam c =>
    cases c with
    | lam => exact (nr trivial).elim
    | var i =>
      cases i with
      | zero => exact .inr (.inr (.inl rfl))
      | succ => exact .inr (.inr (.inr rfl))
    | app =>
      rw [declaration]
      split
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl rfl)

private theorem accepts_arrow (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (nr : ¬ Returns v) : F1.HasType [] (context n) v arrow := by
  have h := declaration_type nf width
  rcases classes nr with bot | mono | ident | const
  · rw [bot] at h
    exact .inst h (.arr kb kb)
  · exact mono ▸ h
  · rw [ident] at h
    exact .inst h kb
  · rw [const] at h
    exact .inst h kb

private theorem accepts_id (nf : redexes v = 0) (width : freeWidth v ≤ n)
    (nr : ¬ Returns v) (no : declaration v ≠ arrow) :
    F1.HasType [] (context n) v idTy := by
  have h := declaration_type nf width
  rcases classes nr with bot | mono | ident | const
  · rw [bot] at h
    exact .inst h (.all (.arr (.var rfl) (.var rfl)))
  · exact (no mono).elim
  · exact ident ▸ h
  · obtain ⟨c,rfl⟩ : ∃ c, v = .lam c := by
      cases v with
      | var | app => simp [declaration,poly,bottom] at const
      | lam c => exact ⟨c,rfl⟩
    rw [const] at h
    apply F1.HasType.gen
    have old : F1.HasType [.star] ((context n).map (Ty.rename Nat.succ)) (.lam c) poly := by
      have up := F1Abstraction.type_subst (e := [.star]) (s := Ty.var) h (by simp)
      simpa [context,bottom,poly,Ty.rename,Ty.subst,upRen,liftSub] using up
    have k : F1.HasKind [.star] (.var 0) .star := .var rfl
    have toBot : F1.HasType [.star] ((context n).map (Ty.rename Nat.succ)) (.lam c)
        (.arr (.var 0) bottom) := .inst old k
    obtain ⟨_,_,body,dom,cod⟩ := F1Abstraction.arrow_view toBot
    exact .conv (.lam (F1.conv_wellKinded dom).2 (.inst (.conv body cod kb) k))
      (.arr dom.sym (.refl k)) (.arr k k)

/-- Typings requested of the original supplier m. Its normal image v
determines which ones are required. No equality m = v is assumed. -/
structure Offers (n : Nat) (m v : Term) : Prop where
  mono : ∃ a, F1.HasType [] (context n) m (.arr bottom a)
  family : ¬ Active v →
    ∃ a, F1.HasType [] (context n) m (.all .star (.arr (.var 0) a))
  plain : ¬ Returns v → F1.HasType [] (context n) m (declaration v)
  call : ¬ Returns v → F1.HasType [] (context n) m (.arr bottom bottom)
  identity : ¬ Returns v → declaration v ≠ .arr bottom bottom →
    F1.HasType [] (context n) m (.all .star (.arr (.var 0) (.var 0)))

theorem offers_normal (nf : redexes v = 0) (width : freeWidth v ≤ n) : Offers n v v :=
  ⟨normal_arrow nf width, normal_family nf width, fun _ => declaration_type nf width,
    accepts_arrow nf width, accepts_id nf width⟩

private def Universal (b : Term) (p : Ty) : Prop :=
  F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧
    ∀ v n m, Ready b v → Offers n m v → Serves n p m

private theorem choose (nf : redexes b = 0) (good : Ready b u)
    (fits : ∀ v n m, Ready b v → Offers n m v → F1.HasType [] (context n) m (declaration u)) :
    ∃ p, Universal b p := by
  let n := freeWidth (.lam b)
  let k := max n (freeWidth u)
  obtain ⟨nu,w,dev,normal⟩ := good
  have width : freeWidth b ≤ k+1 := by simp only [k,n,freeWidth]; omega
  obtain ⟨hu,all⟩ := CriticalPositiveCall.uniform nf nu (Nat.le_max_right n _) width
  obtain ⟨t,body,_⟩ := all w (CriticalPositiveCall.of_develop dev) normal
  have lam := F1.HasType.lam (F1.Boundary.typing_is_proper hu) body
  have trim := take_context lam (n := n) (Nat.le_refl _)
  refine ⟨.arr (declaration u) t,?_,?_⟩
  · simpa [context,k,n,List.take_replicate,Nat.min_eq_left (Nat.le_max_left _ _)] using trim
  · intro v j m ready offered f fn
    exact ⟨_,.app fn (typing_weaken_head (fits v j m ready offered) _)⟩

/-- A nonempty collection of inputs that never return a lambda has
a member whose declaration is available from every input's offers. -/
theorem common (E : Term → Prop) (someE : ∃ v, E v) (nr : ∀ v, E v → ¬ Returns v) :
    ∃ u, E u ∧ ∀ v n m, E v → Offers n m v →
      F1.HasType [] (context n) m (declaration u) := by
  by_cases arr : ∃ u, E u ∧ declaration u = arrow
  · obtain ⟨u,ready,eq⟩ := arr
    refine ⟨u,ready,?_⟩
    intro v n m h offered
    rw [eq]
    exact offered.call (nr v h)
  by_cases ident : ∃ u, E u ∧ declaration u = idTy
  · obtain ⟨u,ready,eq⟩ := ident
    refine ⟨u,ready,?_⟩
    intro v n m h offered
    rw [eq]
    exact offered.identity (nr v h) (fun he => arr ⟨v,h,he⟩)
  have rest : ∀ v, E v → declaration v = bottom ∨ declaration v = poly := by
    intro v h
    rcases classes (nr v h) with e | e | e | e
    · exact .inl e
    · exact (arr ⟨v,h,e⟩).elim
    · exact (ident ⟨v,h,e⟩).elim
    · exact .inr e
  by_cases const : ∃ u, E u ∧ declaration u = poly
  · obtain ⟨u,ready,eq⟩ := const
    refine ⟨u,ready,?_⟩
    intro v n m h offered
    rw [eq]
    have typed := offered.plain (nr v h)
    rcases rest v h with bot | same
    · rw [bot] at typed
      exact .inst typed (.all (.arr (.var rfl) kb))
    · exact same ▸ typed
  obtain ⟨u,hu⟩ := someE
  refine ⟨u,hu,?_⟩
  intro v n m h offered
  have eq : ∀ w, E w → declaration w = bottom :=
    fun w hw => (rest w hw).resolve_right (fun e => const ⟨w,hw,e⟩)
  rw [eq u hu,← eq v h]
  exact offered.plain (nr v h)

private theorem no_return (nf : redexes b = 0)
    (nr : ∀ v, Ready b v → ¬ Returns v) : ∃ p, Universal b p := by
  have first : Ready b (.var 0) := by
    refine ⟨rfl,_,.refl _,?_⟩
    have eq : inst b (.var 0) = rename Nat.pred b := by
      rw [inst,← VariableSpine.subst_vars]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq,VariableSpine.redexes_rename,nf]
  obtain ⟨_,good,all⟩ := common (Ready b) ⟨_,first⟩ nr
  exact choose nf good all

private theorem universal (nf : redexes b = 0) : ∃ p, Universal b p := by
  have width : freeWidth b ≤ freeWidth (.lam b) + 1 := by simp only [freeWidth]; omega
  by_cases someRet : ∃ v, Ready b v ∧ Returns v
  · obtain ⟨v,rv,ret⟩ := someRet
    have one := limits nf rv
    by_cases both : ∃ u, Ready b u ∧ Active u ∧ Returns u
    · obtain ⟨u,ru,act,also⟩ := both
      obtain ⟨t,h⟩ := supply_fixed also act nf width (limits nf ru)
      refine ⟨_,h,?_⟩
      intro _ _ _ _ offered
      obtain ⟨_,hv⟩ := offered.mono
      exact from_fixed hv
    by_cases someAct : ∃ u, Ready b u ∧ Active u
    · obtain ⟨u,ru,act⟩ := someAct
      obtain ⟨t,h⟩ := supply_mixed ret act nf width one (limits nf ru)
      refine ⟨_,h,?_⟩
      intro a _ _ ha offered
      apply from_mixed
      by_cases ac : Active a
      · exact .inl (offered.call (fun re => both ⟨a,ha,ac,re⟩))
      · exact .inr (offered.family ac)
    · obtain ⟨t,h⟩ := supply_flexible ret nf width one
      refine ⟨_,h,?_⟩
      intro a _ _ ha offered
      obtain ⟨_,hv⟩ := offered.family (fun ac => someAct ⟨a,ha,ac⟩)
      exact from_flexible hv
  · exact no_return nf (fun v hv re => someRet ⟨v,hv,re⟩)

/-- The same selection works with any supplier of the relevant typings
for an eligible image. Only the operator itself needs to be normal here. -/
theorem select (nf : redexes b = 0) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ v n m, Ready b v → Offers n m v → Serves n p m := by
  obtain ⟨p,h,calls⟩ := universal nf
  exact ⟨p,fun _ le => FreeOperand.grow h le,calls⟩

/-- Pick a single closed type from b alone. It works in every sufficiently
large context and at every eligible input, even with more free variables. -/
theorem uniform (nf : redexes b = 0) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ v n, Ready b v → freeWidth v ≤ n → Serves n p v := by
  obtain ⟨p,op,calls⟩ := select nf
  exact ⟨p,op,fun v n good sz => calls v n v good (offers_normal good.1 sz)⟩

open RoundPairSelf (body)

/-- Apply the same operator to each input. The receiver is free variable
zero. Under d it moves to index one, and so do the inputs' free variables. -/
def program (b : Term) (vs : List Term) : Term := .app (.lam (body vs)) (.lam b)

/-- The same p works simultaneously for every list and every context size. -/
theorem shared (nf : redexes b = 0) :
    ∃ p, ∀ (vs : List Term) (k : Nat), freeWidth (.lam b) ≤ k+1 →
      (∀ v ∈ vs, Ready b v ∧ freeWidth v ≤ k+1) →
      F1.HasType [] (context (k+1)) (.lam b) p ∧
        F1.HasType [] (p :: context (k+1)) (body vs) bottom := by
  obtain ⟨p,op,calls⟩ := uniform nf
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

theorem at_bottom (nf : redexes b = 0) (vs : List Term) (size : freeWidth (.lam b) ≤ k+1)
    (ready : ∀ v ∈ vs, Ready b v ∧ freeWidth v ≤ k+1) :
    F1.HasType [] (context (k+1)) (program b vs) bottom := by
  obtain ⟨p,h⟩ := shared nf
  obtain ⟨op,client⟩ := h vs k size ready
  exact .app (.lam (F1.Boundary.typing_is_proper op) client) op

theorem typable (nf : redexes b = 0) (vs : List Term) (ready : ∀ v ∈ vs, Ready b v) :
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
  have typed := at_bottom (k := k) nf vs (by unfold k; omega)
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
    obtain ⟨_,w,finish,nw⟩ := ready v (by simp)
    have unshift : inst (rename Nat.succ v) (.lam b) = v := by
      simp only [inst,TermCandidates.subst_rename]
      exact (VariableSpine.subst_vars v id).trans (rename_id _)
    change ∃ n w, Develop (.app (inst (body vs) (.lam b))
        (.app (.lam b) (inst (rename Nat.succ v) (.lam b)))) n ∧ _
    rw [unshift]
    refine ⟨_,_,.app first (.beta (.refl b) (.refl v) used),.app last finish,?_,by simp⟩
    cases g with
    | lam c => exact (ne c rfl).elim
    | app | var => unfold redexes; rw [nf,nw]; rfl

/-- Nonemptiness and use of x are needed here to certify the selected
contractions as non-erasing. The typing theorem requires neither. -/
theorem three (used : 0 < occurrences 0 b) (ne : vs ≠ []) (ready : ∀ v ∈ vs, Ready b v) :
    ∃ m n w, Develop (program b vs) m ∧ Develop m n ∧ Develop n w ∧ redexes w = 0 := by
  obtain ⟨n,w,l,r,nf,_⟩ := rounds used vs ready
  have outer : 0 < occurrences 0 (body vs) := by
    cases vs with
    | nil => contradiction
    | cons => simp [body,occurrences]; omega
  exact ⟨_,n,w,.beta (.refl _) (.refl _) outer,l,r,nf⟩

end FrontierResearch.Lowering.Batch
