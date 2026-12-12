import FrontierResearch.Lowering.NestPath
import FrontierResearch.Lowering.NestReturn
import FrontierResearch.Lowering.NestFlat
import FrontierResearch.Lowering.NestIdentity

namespace FrontierResearch.Lowering.Nest
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open NestCore (Ready)
open NestPath (body program Ends)
open NestIdentity (ident poly)

private theorem flat (nf : redexes (.lam c) = 0) (act : Active (.lam (.lam c)))
    (nr : ∀ v, Seen (.lam c) v → ¬ Returns v) : Solution (.lam c) := by
  by_cases any : ∃ v u, Pair (.lam c) v u
  · obtain ⟨v,u,h⟩ := any
    have nonlam : ∀ d, c ≠ .lam d := by
      rintro d rfl
      have no := nr _ h.right
      cases h.inner with
      | lam step =>
        cases step
        exact no trivial
    have ne : c ≠ .var 1 := by rintro rfl; exact act rfl
    by_cases active : ∃ z, Seen (.lam c) z ∧ Active z
    · obtain ⟨z,hz,az⟩ := active
      have arg := BatchShape.limits nf hz.ready
      refine ⟨_,NestFlat.flat_operator az arg nonlam ne nf,?_⟩
      intro w _ _ _ hw off
      exact endomorphism (off.call (nr _ hw.left))
    have allPassive : ∀ w, Seen (.lam c) w → ¬ Active w :=
      fun w s a => active ⟨w,s,a⟩
    by_cases id : ∃ z, Pair (.lam c) Term.identity z
    · obtain ⟨z,hz⟩ := id
      refine ⟨.arr ident ident,fun _ sz => NestIdentity.operator hz (nr _ hz.right)
        (allPassive _ hz.right) sz,?_⟩
      intro w _ _ _ hw off
      exact endomorphism (NestIdentity.offer_id off (nr _ hw.left) (allPassive _ hw.left))
    · have pass := NestUse.passive nf h (allPassive _ h.right)
      have ny : c ≠ .var 0 := by rintro rfl; exact act rfl
      refine ⟨.arr poly poly,NestFlat.passive_poly_operator nf pass nonlam ne ny,?_⟩
      intro w _ _ _ hw off
      exact endomorphism (NestIdentity.offer_poly off (nr _ hw.left) (allPassive _ hw.left)
        (by rintro rfl; exact id ⟨_,hw⟩))
  · refine ⟨declaration (.lam (.lam c)),fun _ sz => CriticalPositiveCall.declaration_type nf sz,?_⟩
    intro v u _ _ h
    exact (any ⟨v,u,h⟩).elim

/-- One declaration fixed before the entire family and all iteration counts.
The input condition only mentions the double substitution. -/
theorem uniform (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ m n, Ready b m → freeWidth m ≤ n → Iterates n p m := by
  apply NestCore.select nf used
  rintro c rfl hit
  by_cases ret : ∃ v, Seen (.lam c) v ∧ Returns v
  · exact NestReturn.solve nf hit ret
  · exact flat nf hit (fun v s r => ret ⟨v,s,r⟩)

/-- Both occurrences of the same head can use the chosen p. -/
theorem twice (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ m n, Ready b m → freeWidth m ≤ n → Twice n p m := by
  obtain ⟨p,op,all⟩ := uniform nf used
  exact ⟨p,op,fun m n h w => Iterates.twice (all m n h w)⟩

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- A single literal client may request different positive call counts. -/
theorem shared (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, ∀ (xs : List (Nat × Term)) (k : Nat), freeWidth (.lam b) ≤ k+1 →
      (∀ x ∈ xs, 0 < x.1 ∧ Ready b x.2 ∧ freeWidth x.2 ≤ k+1) →
      F1.HasType [] (context (k+1)) (.lam b) p ∧
        F1.HasType [] (p :: context (k+1)) (body xs) bottom := by
  obtain ⟨p,op,go⟩ := uniform nf used
  refine ⟨p,?_⟩
  intro xs k size ready
  have supply := op _ size
  refine ⟨supply,?_⟩
  induction xs with
  | nil => exact .var rfl kb
  | cons x xs ih =>
    obtain ⟨j,m⟩ := x
    have prior := ih (fun a ha => ready a (by simp [ha]))
    obtain ⟨pos,h,sz⟩ := ready (j,m) (by simp)
    cases j with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ j =>
      obtain ⟨_,arg⟩ := go m _ h sz (f := .var 0)
        (.var rfl (F1.Boundary.typing_is_proper supply)) j
      exact .app (.inst prior (.arr (F1.Boundary.typing_is_proper arg) kb)) arg

theorem at_bottom (nf : redexes b = 0) (used : 0 < occurrences 0 b) (xs : List (Nat × Term))
    (size : freeWidth (.lam b) ≤ k+1)
    (ready : ∀ x ∈ xs, 0 < x.1 ∧ Ready b x.2 ∧ freeWidth x.2 ≤ k+1) :
    F1.HasType [] (context (k+1)) (program b xs) bottom := by
  obtain ⟨_,h⟩ := shared nf used
  obtain ⟨op,client⟩ := h xs k size ready
  exact .app (.lam (F1.Boundary.typing_is_proper op) client) op

theorem typable (nf : redexes b = 0) (used : 0 < occurrences 0 b) (xs : List (Nat × Term))
    (ready : ∀ x ∈ xs, 0 < x.1 ∧ Ready b x.2) : F1.Typable (program b xs) := by
  let widths := xs.map (fun x => freeWidth x.2)
  let k := freeWidth (.lam b) + widths.sum
  have bound : ∀ v ∈ widths, v ≤ widths.sum := by
    unfold widths
    generalize xs.map _ = ws
    intro v mem
    induction ws with
    | nil => contradiction
    | cons a rest ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with eq | tail
      · omega
      · have := ih tail
        omega
  have typed := at_bottom (k := k) nf used xs (by unfold k; omega)
    (fun x hx => ⟨(ready x hx).1,(ready x hx).2,by
      have := bound _ (List.mem_map_of_mem (f := fun y : Nat × Term => freeWidth y.2) hx)
      unfold k; omega⟩)
  exact ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,typed⟩

/-- If the actual k-fold expansions finish in the last round, k ≥ 2,
both typing and the three-round path hold for the literal program. -/
theorem of_expansions (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (ne : xs ≠ []) (ok : ∀ x ∈ xs, 2 ≤ x.1 ∧ Ends b x.1 x.2) :
    F1.Typable (program b xs) ∧
      ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  constructor
  · apply typable nf used
    intro x hx
    obtain ⟨le,endk⟩ := ok x hx
    exact ⟨by omega,NestPath.ready used le endk⟩
  · exact NestPath.three used ne (fun x hx =>
      ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) (ok x hx).1,(ok x hx).2⟩)

end FrontierResearch.Lowering.Nest
