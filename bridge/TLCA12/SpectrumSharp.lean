import TLCA12.SpectrumAppend
import TLCA12.CyclicCriterion

/-! A nonempty suffix on the other side of a single comparison can
change the set of typing orders from empty to all natural numbers.
The separating normal term is provided by the sharing theorem. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Network Scheme LiftSite Return

variable {X : Type} {D : Alphabet X} {a b : List X}

private theorem length (e : Same D a b) : a.length = b.length := by
  induction e with
  | refl | swap => rfl
  | cons _ ih => simp [ih]
  | trans _ _ ih gh => exact ih.trans gh

theorem noSchedule (D : Alphabet X) (h : a.length < b.length) :
    ¬ Schedulable D (loop a b) := by
  rintro ⟨s,ok⟩
  obtain ⟨w,z,f,g⟩ := ok () () (by simp [loop])
  have u := length f
  have v := length g
  simp only [loop,List.length_append] at u v
  omega

theorem receive [DecidableEq X] (D : Alphabet X) (a q : List X) (nonempty : q ≠ []) :
    ∃ t : Tm, t.Normal ∧
      (∀ i, At D i (loop a (a ++ q)) (fun _ => some t)) ∧
      (∀ i, ¬ At D i (loop a a) (fun _ => some t)) := by
  have fin : FiniteGraph Unit := ⟨[()],by simp,by rintro ⟨⟩; simp⟩
  have strict : a.length < (a ++ q).length := by
    cases q <;> simp_all
  obtain ⟨m,norm,lit,bad⟩ := Cyclic.failure fin fin (noSchedule D strict)
  have eq : (fun _ : Unit => some (m ())) = fun v => some (m v) := by
    funext v
    cases v
    rfl
  refine ⟨m (),norm (),?_,?_⟩
  · intro i
    rw [eq]
    exact (lit i).test
  · intro i sol
    rw [eq] at sol
    have plan : Schedulable D (loop a a) := by
      refine ⟨fun _ => a,fun _ _ _ => ⟨[],[],?_,.refl _⟩⟩
      simp only [loop,List.append_nil]
      exact .refl _
    exact bad ((Offset.iff_order plan).mp sol).omega

end TLCA12.Offset.Spectrum
