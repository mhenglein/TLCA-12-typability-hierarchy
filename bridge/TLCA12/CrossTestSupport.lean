import TLCA12.CrossTestCriterion

/-! No sending letters are needed to generate a nonempty final language.
Taking the residual of a prefix uses only letters of that prefix. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Adapter PairShape.Probe

private theorem append {x : List X} (eq : ends D G p = Divides D x) :
    ends D G (e::p) = after D (G.take e) (language D x (G.give e)) := by
  rw [after_eq,show reach D G p (G.give e) = language D x (G.give e)
    by funext t; unfold reach; rw [eq]; rfl]

private theorem attach (D : Alphabet X) (a b : List X) :
    after D a (Divides D b) = Divides D (a ++ b) := by
  funext t
  apply propext
  constructor
  · rintro ⟨z,h,u,r⟩
    exact ⟨u,by rw [List.append_assoc]; exact h.trans (r.pre _)⟩
  · rintro ⟨u,h⟩
    rw [List.append_assoc] at h
    exact ⟨_,h,u,.refl _⟩

theorem support [DecidableEq X] {letters : List X} (all : ∀ e, ∀ x ∈ G.take e, x ∈ letters)
    (run : ends D G p t) :
    ∃ a, ends D G p = Divides D a ∧ (∀ x ∈ a, x ∈ letters) ∧ a.length ≤ t.length := by
  induction p generalizing t with
  | nil =>
    refine ⟨[],?_,by simp,Nat.zero_le _⟩
    funext u
    exact propext ⟨fun _ => ⟨u,.refl _⟩,fun _ => ⟨u,.refl _⟩⟩
  | cons e p ih =>
    obtain ⟨m,prior,w,hg,_⟩ := WalkTest.extend.mp run
    obtain ⟨a,form,inc,_⟩ := ih prior
    obtain ⟨y,h⟩ := (show Divides D a m from form ▸ prior)
    obtain ⟨b,_,sub,eq⟩ := PairShape.Probe.residual (Return.overlap (hg.symm.trans h))
    have next : ends D G (e::p) = Divides D (G.take e ++ b) := by
      rw [append form,eq,attach]
    refine ⟨_,next,?_,WalkTest.size (next ▸ run)⟩
    intro x hx
    rcases List.mem_append.mp hx with he|hb
    · exact all e x he
    · exact inc x (sub x hb)

end TLCA12.Offset.CrossTest
