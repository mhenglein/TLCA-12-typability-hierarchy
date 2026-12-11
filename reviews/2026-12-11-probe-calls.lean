import FrontierResearch.Lowering.ProbeCalls
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbeCallsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ProbePadding ProbeCalls CriticalDemands
open FreeHeadLowering (bottom)

private abbrev un := Kind.arr .star .star
private abbrev bin := Kind.arr .star un
private abbrev r := [Kind.star,un]
private abbrev f (i j : Nat) := Ty.app (.var i) (.var j)
private abbrev live := Ty.all un (.all .star (.arr (f 3 0) (f 1 2)))

-- In the domain of the identity the innermost scope is Y G X F.
-- F Y and G X use both blocks before padding adds two distinct kinds.
theorem padded : Fits [bin,.star,un,.star] [] [] Term.identity := by
  have k : F1.HasKind r live .star :=
    .all (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))
  have base : Fits r [] [] Term.identity :=
    ⟨.all un (.all .star (.arr live live)),.gen (.gen (.lam k (.var rfl k))),
      live,live,.refl,f 3 0,f 1 2,.refl⟩
  exact pad (l := [bin]) (u := [.star]) (by simp [SubjectPreservation.WellFormed])
    base ⟨inferInstance,trivial⟩ ⟨inferInstance,trivial⟩

private abbrev J := Ty.arr bottom bottom
private abbrev K := Ty.arr J J
private abbrev J' := Ty.all .star J
private abbrev K' := Ty.all .star (.arr J' J')
private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev H := Ty.arr K (.arr K' U)
private abbrev first : Call := ⟨[],[bottom],.var 0,K⟩
private abbrev second : Call := ⟨[],[bottom],.var 0,K'⟩
private abbrev third : Call := ⟨[.star],[bottom],.app (.var 0) (.var 0),.var 0⟩

private theorem kb : F1.HasKind e bottom .star := .all (.var rfl)
private theorem ku : F1.HasKind e U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kJ : F1.HasKind e J .star := .arr kb kb
private theorem kJ' : F1.HasKind e J' .star := .all kJ
private theorem wf : SubjectPreservation.WellFormed e [bottom] := by
  simpa [SubjectPreservation.WellFormed] using (kb (e := e))

-- These use the two incompatible declarations P and Q as the original operators.
private theorem one : Valid first := by
  refine ⟨trivial,wf,?_⟩
  exact .app (.inst positive kb) (.lam kJ (.var rfl kJ))
private theorem two : Valid second := by
  refine ⟨trivial,wf,?_⟩
  exact .app (.inst FreeHeadConflict.padded kb) (.gen (.lam kJ' (.var rfl kJ')))

-- A different body and open result, with generalization and instantiation
-- on the application after it has been formed.
private theorem three : Valid third := by
  refine ⟨⟨inferInstance,trivial⟩,wf,?_⟩
  have v : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have fn : F1.HasType [.star,.star] [bottom] subject (.arr (.all .star (.arr U U)) (.var 0)) :=
    ProbeRealization.at_row (r := [.star]) ⟨inferInstance,trivial⟩
      (.var rfl) (.var rfl) ku v
  have x : F1.HasType [.star,.star,.star] [U,bottom] (.var 0) U := .var rfl ku
  have body : F1.HasType [.star,.star] [bottom] (.lam (.app (.var 0) (.var 0)))
      (.all .star (.arr U U)) := .gen (.lam ku (.app (.inst x ku) x))
  have gen := F1.HasType.gen (k := .star) (g := [bottom]) (.app fn body)
  exact .inst gen (.var rfl)

theorem shared : ∃ p, F1.HasType [] [bottom] subject p ∧ Replays p first ∧
    Replays p second ∧ Replays p third := by
  obtain ⟨p,prod,each⟩ := programs (cs := [first,second,third,second]) (n := 1) (by decide) (by
    intro c mem
    simp at mem
    rcases mem with rfl | rfl | rfl | rfl <;> first | exact one | exact two | exact three)
    (by
      intro c mem
      simp at mem
      rcases mem with rfl | rfl | rfl | rfl <;> rfl)
  exact ⟨p,prod,(each first (by simp)).1,(each second (by simp)).1,(each third (by simp)).1⟩

-- (λx.λh.h (x I) (x I)) N with the continuation's two input types fixed.
private abbrev use := Term.app (.var 1) Term.identity
private abbrev program := Term.app (.lam (.lam (.app (.app (.var 0) use) use))) subject

theorem original : F1.HasType [] [bottom] program (.arr H U) := by
  obtain ⟨p,prod,l,r,_⟩ := shared
  have kp := F1.Boundary.typing_is_proper prod
  have kh : F1.HasKind [] H .star := .arr (.arr kJ kJ) (.arr (.all (.arr kJ' kJ')) ku)
  have h : F1.HasType [] [H,p,bottom] (.var 0) H := .var rfl kh
  have a : F1.HasType [] [H,p,bottom] use K := SubjectPreservation.typing_weaken_head l H
  have b : F1.HasType [] [H,p,bottom] use K' := SubjectPreservation.typing_weaken_head r H
  exact .app (.lam kp (.lam kh (.app (.app h a) b))) prod

example : ¬ Common 1 subject [P,FreeHeadConflict.Q] := FreeHeadConflict.conflict.2.2

#print axioms original
#print axioms padded
end ProbeCallsReview
