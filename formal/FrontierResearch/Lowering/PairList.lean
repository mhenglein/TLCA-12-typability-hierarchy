import FrontierResearch.Lowering.PairSelection
import FrontierResearch.Lowering.PairOffers

/-! One p, before any choice of context width, list or self-depth.
An input never has to expose a lambda at an intermediate step. -/
namespace FrontierResearch.Lowering.PairList
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open SelfSteps (Two Three)
open NestPath (Ends)
open NestSpec (chain)
open SelfClient (Eligible nestedBody nested)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- The paths from the entire client and from the separate inputs can
be chosen independently. Join them on the normal side only. -/
private theorem body (unif : PairSelection.Uniform b p)
    (fn : F1.HasType [] (p :: context (n+1)) (.var 0) p)
    (prep : SelfPath.Prepared b xs)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Two a.2 ∧ freeWidth a.2 ≤ n+1) :
    F1.HasType [] (p :: context (n+1)) (NestPath.body xs) bottom := by
  induction xs with
  | nil => exact .var rfl kb
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    obtain ⟨pos,⟨t,v,first,second,nv⟩,width⟩ := ok (k,m) (by simp)
    have prev := ih (fun a h => prep a (by simp [h])) (fun a h => ok a (by simp [h]))
    cases k with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ k =>
      have test := SelfEarly.reconcile first second nv (prep (k+1,m) (by simp))
      have offered := PairOffers.provides first second nv width
      obtain ⟨_,arg⟩ := unif.2.2 nv test offered fn
      exact .app (.inst prev (.arr (F1.Boundary.typing_is_proper arg) kb)) arg

def Inputs (xs : List (Nat × Term)) := ∀ a ∈ xs, 0 < a.1 ∧ Two a.2

/-- All ordinary clients and all self-clients at this p. Even a single
successful self-test allows every further depth for typing. -/
def Uniform (b : Term) :=
  ∃ p, (Eligible b → SelfSpec.Repeats p) ∧ ∀ (xs : List (Nat × Term)) (n : Nat),
    freeWidth (.lam b) ≤ n+1 →
    (∀ a ∈ xs, 0 < a.1 ∧ Two a.2 ∧ freeWidth a.2 ≤ n+1) →
    SelfPath.Prepared b xs →
    F1.HasType [] (context (n+1)) (.lam b) p ∧
    F1.HasType [] (p :: context (n+1)) (NestPath.body xs) bottom ∧
    F1.HasType [] (context (n+1)) (NestPath.program b xs) bottom ∧
    (Eligible b → ∀ k, F1.HasType [] (p :: context (n+1)) (nestedBody xs k) bottom ∧
      F1.HasType [] (context (n+1)) (nested b xs k) bottom)

theorem uniform (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Uniform b := by
  obtain ⟨p,h⟩ := PairSelection.choose nf used
  refine ⟨p,h.2.1,?_⟩
  intro xs n sz ok prep
  have src := FreeOperand.grow h.1 sz
  have kp := F1.Boundary.typing_is_proper src
  have fn : F1.HasType [] (p :: context (n+1)) (.var 0) p := .var rfl kp
  have prev := body h fn prep ok
  refine ⟨src,prev,.app (.lam kp prev) src,?_⟩
  intro self k
  obtain ⟨_,arg⟩ := h.2.1 self fn k
  have typed : F1.HasType [] (p :: context (n+1)) (nestedBody xs k) bottom :=
    .app (.inst prev (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
  exact ⟨typed,.app (.lam kp typed) src⟩

private theorem bounds (b : Term) (xs : List (Nat × Term)) :
    ∃ n, freeWidth (.lam b) ≤ n+1 ∧ ∀ a ∈ xs, freeWidth a.2 ≤ n+1 := by
  induction xs with
  | nil => exact ⟨_,Nat.le_succ _,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,le,bound⟩ := ih
    refine ⟨n + freeWidth a.2,by omega,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|tail
    · omega
    · have := bound x tail
      omega

private theorem done (h : F1.HasType [] (context n) m bottom) : F1.Typable m :=
  ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,h⟩

theorem ordinary (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (inputs : Inputs xs) (path : Three (NestPath.program b xs)) :
    F1.Typable (NestPath.program b xs) := by
  have prep : SelfPath.Prepared b xs := by
    by_cases ne : xs = []
    · subst xs; intro a h; contradiction
    · exact (SelfPath.ordinary nf used (fun a ha => (inputs a ha).1) ne).mp path
  obtain ⟨n,sz,width⟩ := bounds b xs
  obtain ⟨_,_,all⟩ := uniform nf used
  have h := all xs n sz (fun a ha => ⟨(inputs a ha).1,(inputs a ha).2,width a ha⟩) prep
  exact done h.2.2.1

/-- A path at any one self-depth types the original program at *all*
self-depths with the same raw external inputs. -/
theorem all_depths (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (inputs : Inputs xs) (path : Three (nested b xs k)) :
    ∀ j, F1.Typable (nested b xs j) := by
  obtain ⟨prep,finish⟩ := (SelfPath.nested nf used).mp path
  obtain ⟨n,sz,width⟩ := bounds b xs
  obtain ⟨_,_,all⟩ := uniform nf used
  have h := all xs n sz (fun a ha => ⟨(inputs a ha).1,(inputs a ha).2,width a ha⟩) prep
  exact fun j => done (h.2.2.2 (SelfTyping.eligible used finish) j).2

end FrontierResearch.Lowering.PairList
