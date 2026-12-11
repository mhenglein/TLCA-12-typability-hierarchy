import FrontierResearch.Lowering.ProbeJoin
import FrontierResearch.Lowering.ProbeReflection
import FrontierResearch.Lowering.CallCompatibleIdentity

/-! For a finite list of closed F₁ endpoints, a common unrestricted
declaration of N can be replaced by a single first-order declaration. -/
namespace FrontierResearch.Lowering.ProbeSharing
open Problem5 Problem5.Omega CallDichotomy CriticalDemands
open FreeHeadLowering (bottom)
open DomainProbe ProbeRequests ArrowPrefixes ProbeReflection ProbeRealization

theorem form (h : Request r e t) : Form (Pair r) t := by
  induction h with
  | @arrow _ a b c d _ _ _ _ _ =>
    exact .arrow ⟨OpenObservations.quantify r (.arr a b),c,.refl,a,b,.refl⟩ .refl
  | all _ ih => exact .all ih .refl
  | conv _ cv ih => exact ih.conv (F1.Embedding.conv_embed cv)

theorem unique (h : Request r e t) (k : Request s d t) : r = s := by
  obtain ⟨q,a,b,c,w,cv⟩ := describe (form k)
  exact ProbePrefixes.identify (form h) cv

theorem wf : ∀ a ∈ context n, HasKind d a .star := by
  intro a mem
  exact (List.mem_replicate.mp mem).2 ▸ HasKind.all (.var rfl)

/-- The result type can be kept when it is first-order. The source
context for z may be arbitrary. The output context gives z bottom. -/
theorem lower_one (kt : F1.HasKind e t .star) (prod : HasType d g subject t)
    (ok : ∀ a ∈ g, HasKind d a .star) : F1.HasType e [bottom] subject t := by
  obtain ⟨_,h⟩ := ArrowPrefixes.fix (ProbePrefixes.result prod ok)
  exact of_request (extract kt h)

theorem classify (enough : 1 ≤ n) :
    F1.HasType [] (context n) subject t ↔ ∃ r, Request r [] t := by
  constructor
  · intro low
    obtain ⟨r,h⟩ := ArrowPrefixes.fix (ProbePrefixes.result (F1.Embedding.hasType_embed low) wf)
    exact ⟨r,extract (F1.Boundary.typing_is_proper low) h⟩
  · rintro ⟨r,h⟩
    exact FreeOperand.grow (n := 1) (of_request h) enough

theorem requests {xs : List Ty} (prod : HasType d g subject p) (ok : ∀ a ∈ g, HasKind d a .star)
    (uses : ∀ t ∈ xs, HasType e [p] (.var 0) t)
    (low : ∀ t ∈ xs, F1.HasKind [] t .star) : ∃ r, ∀ t ∈ xs, Request r [] t := by
  obtain ⟨r,all⟩ := ProbePrefixes.shared prod ok
  exact ⟨r,fun t mem => extract (low t mem) (all (uses t mem))⟩

private theorem accumulate (first : Request r [] t) (rest : ∀ b ∈ xs, Request r [] b) :
    ∃ p, Request r [] p ∧ ∀ b ∈ t :: xs, Serves p b := by
  induction xs generalizing t with
  | nil =>
    refine ⟨t,first,?_⟩
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact .var rfl (F1.Boundary.typing_is_proper (of_request first))
  | cons a xs ih =>
    obtain ⟨p,h,use⟩ := ih (rest a (by simp)) (fun b mem => rest b (List.mem_cons_of_mem _ mem))
    obtain ⟨q,k,left,right⟩ := ProbeJoin.join first h
    refine ⟨q,k,?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact left
    · exact CallCompatibleIdentity.use_at (use b tail) right

/-- An exact criterion, including repeated, singleton and empty lists. -/
theorem common_iff (enough : 1 ≤ n) :
    Common n subject xs ↔ ∃ r, ∀ t ∈ xs, Request r [] t := by
  constructor
  · rintro ⟨p,prod,uses⟩
    exact requests (F1.Embedding.hasType_embed prod) wf
      (fun a mem => F1.Embedding.hasType_embed (uses a mem))
      (fun a mem => F1.Boundary.typing_is_proper (uses a mem))
  · rintro ⟨r,all⟩
    cases xs with
    | nil => exact ⟨P,FreeOperand.grow (n := 1) positive enough,by simp⟩
    | cons a xs =>
      obtain ⟨p,req,use⟩ := accumulate (all a (by simp))
        (xs := xs) (fun b mem => all b (List.mem_cons_of_mem _ mem))
      exact ⟨p,(classify enough).mpr ⟨r,req⟩,use⟩

/-- A common source can use higher kinds internally. Only the requested
endpoints need closed first-order kinding. No individual typings required. -/
theorem lower (enough : 1 ≤ n) (prod : HasType d g subject p)
    (ok : ∀ a ∈ g, HasKind d a .star) (uses : ∀ t ∈ xs, HasType e [p] (.var 0) t)
    (low : ∀ t ∈ xs, F1.HasKind [] t .star) : Common n subject xs :=
  (common_iff enough).mpr (requests prod ok uses low)

theorem pair (ka : F1.HasKind [] a .star) (kb : F1.HasKind [] b .star)
    (prod : HasType d g subject p) (ok : ∀ t ∈ g, HasKind d t .star)
    (one : HasType e [p] (.var 0) a) (two : HasType e' [p] (.var 0) b) :
    Common 1 subject [a,b] := by
  obtain ⟨r,all⟩ := ProbePrefixes.shared prod ok
  obtain ⟨q,k,u,v⟩ := ProbeJoin.join (extract ka (all one)) (extract kb (all two))
  refine ⟨q,of_request k,?_⟩
  intro t mem
  simp at mem
  rcases mem with rfl | rfl
  · exact u
  · exact v

end FrontierResearch.Lowering.ProbeSharing
