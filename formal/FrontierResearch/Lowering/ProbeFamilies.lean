import FrontierResearch.Lowering.ProbeSharing

/-! When sharing fails on N, two members of the list itself must require
different prefixes. No intermediate summary type is needed. -/
namespace FrontierResearch.Lowering.ProbeFamilies
open Problem5 Problem5.Omega DomainProbe ProbeRequests ProbeSharing CriticalDemands

/-- Even if the two lookups use different kind contexts, the source
declaration would force equality of the internal lists. -/
theorem incompatible (one : Request r [] a) (two : Request s [] b) (diff : r ≠ s)
    (prod : HasType d g subject p) (ok : ∀ t ∈ g, HasKind d t .star)
    (l : HasType e [p] (.var 0) a) (u : HasType e' [p] (.var 0) b) : False := by
  obtain ⟨q,all⟩ := ProbePrefixes.shared prod ok
  have h := ProbeReflection.extract (F1.Boundary.typing_is_proper (ProbeRealization.of_request one))
    (all l)
  have k := ProbeReflection.extract (F1.Boundary.typing_is_proper (ProbeRealization.of_request two))
    (all u)
  exact diff ((unique one h).trans (unique k two))

/-- The first list entry may be fixed in advance. Any failure then
has a conflicting member in the tail. -/
theorem conflict (enough : 1 ≤ n)
    (each : ∀ t ∈ a :: xs, F1.HasType [] (context n) subject t)
    (fail : ¬ Common n subject (a :: xs)) :
    ∃ b ∈ xs, ∃ r s, Request r [] a ∧ Request s [] b ∧ r ≠ s := by
  classical
  obtain ⟨r,one⟩ := (classify enough).mp (each a (by simp))
  by_cases all : ∀ b ∈ xs, Request r [] b
  · apply False.elim
    apply fail
    apply (common_iff enough).mpr
    refine ⟨r,?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact one
    · exact all t tail
  · obtain ⟨b,bad⟩ := Classical.not_forall.mp all
    obtain ⟨mem,no⟩ := Classical.not_forall.mp bad
    obtain ⟨s,two⟩ := (classify enough).mp (each b (List.mem_cons_of_mem _ mem))
    exact ⟨b,mem,r,s,one,two,fun eq => no (eq ▸ two)⟩

/-- Membership includes the diagonal. Thus singleton families still
require one genuine typing, and the empty family succeeds. -/
theorem pairwise (enough : 1 ≤ n) :
    Common n subject xs ↔ ∀ a ∈ xs, ∀ b ∈ xs, Common n subject [a,b] := by
  constructor
  · rintro ⟨p,prod,use⟩ a ma b mb
    refine ⟨p,prod,?_⟩
    intro t mem
    simp at mem
    rcases mem with rfl | rfl
    · exact use _ ma
    · exact use _ mb
  · intro pairs
    cases xs with
    | nil => exact ⟨P,FreeOperand.grow (n := 1) positive enough,by simp⟩
    | cons a xs =>
      obtain ⟨r,all⟩ := (common_iff enough).mp (pairs a (by simp) a (by simp))
      have first := all a (by simp)
      apply (common_iff enough).mpr
      refine ⟨r,?_⟩
      intro b mem
      obtain ⟨s,both⟩ := (common_iff enough).mp (pairs a (by simp) b mem)
      have eq := unique first (both a (by simp))
      exact eq ▸ both b (by simp)

/-- One marked typing whose actual requests share an Fω declaration
suffices to recover the whole original call at its exact F₁ result. -/
theorem restore (first : F1.FirstContext d) (enough : 1 ≤ n)
    (read : Reads n b subject d vs t xs)
    (prod : HasType e g subject p) (ok : ∀ a ∈ g, HasKind e a .star)
    (uses : ∀ a ∈ xs, HasType e' [p] (.var 0) a) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t := by
  have low := (read.result first).2.1
  exact (original_iff first).mpr ⟨xs,read,lower enough prod ok uses
    (fun a mem => F1.Boundary.typing_is_proper (low a mem))⟩

theorem critical (crit : CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs))
    (first : F1.FirstContext d) (enough : 1 ≤ n) (read : Reads n b subject d vs t xs) :
    ∃ a rest, xs = a :: rest ∧
      ∃ u ∈ rest, ∃ r s, Request r [] a ∧ Request s [] u ∧ r ≠ s := by
  have fail := critical_no_common crit first read
  cases xs with
  | nil => exact (fail ⟨P,FreeOperand.grow (n := 1) positive enough,by simp⟩).elim
  | cons a rest => exact ⟨a,rest,rfl,conflict enough (read.result first).2.1 fail⟩

end FrontierResearch.Lowering.ProbeFamilies
