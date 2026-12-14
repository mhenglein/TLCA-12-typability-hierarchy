import TLCA12.AperiodicMachine

/-! An initial window of n symbols on each side suffices to simulate
the first n transitions, with the exact sequence of ports. -/
namespace TLCA12.Offset.Aperiodic
open Scheme Return LongPath Fold

variable {V A : Type}

abbrev Window (A : Type) := Bool → List A

def pack (w : Window A) := (w false).map (Prod.mk false) ++ (w true).map (Prod.mk true)

def add (d : Bool) (a : A) (w : Window A) : Window A :=
  fun b => if b = d then a :: w b else w b

theorem front (d : Bool) (a : A) (w : Window A) :
    Same (stacks A) (pack (add d a w)) ((d,a)::pack w) := by
  cases d
  · simp [pack,add]; exact .refl _
  · have h : ∀ b ∈ (w false).map (Prod.mk false), ¬ (stacks A).dep (true,a) b := by
      intro b hb
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      exact fun h => Bool.noConfusion h
    simpa [pack,add] using (across h ((w true).map (Prod.mk true))).symm

def Covers (n : Nat) (w : Window A) (t : Tape A) :=
  ∀ d i, i < n → (w d)[i]? = some (t d i)

theorem window (n : Nat) (t : Tape A) : ∃ w, Covers n w t := by
  refine ⟨fun d => List.ofFn fun i : Fin n => t d i.val,?_⟩
  intro d i h
  simp [h]

namespace Machine
variable (M : Machine V A) [DecidableEq V] (ports : List (V × A))

theorem window_step (c : Config V A) {w : Window A} {n : Nat}
    (h : Covers (n+1) w c.2) :
    ∃ u, Covers n u (M.step c).2 ∧
      Replace (stacks A) ((M.graph ports).give (c.1,M.read c))
        ((M.graph ports).take (c.1,M.read c)) (pack w) (pack u) := by
  let d := M.move c.1
  let r : Window A := fun b => if b = d then (w b).tail else w b
  have start : w = add d (M.read c) r := by
    funext b
    by_cases e : b = d
    · subst b
      have p := h d 0 (by omega)
      change (w d)[0]? = some (M.read c) at p
      simp only [add,r,ite_eq_left rfl]
      cases k : w d with
      | nil => simp [k] at p
      | cons a l => simp [k] at p; rw [p]; rfl
    · simp [add,r,e]
  refine ⟨add (!d) (M.write c.1) r,?_,pack r,?_,front _ _ _⟩
  · intro b i hi
    by_cases e : b = d
    · subst b
      simpa [step,add,r,d] using h d (i+1) (by omega)
    · have eq : b = !d := Bool.eq_not_of_ne e
      change b ≠ M.move c.1 at e
      cases i with
      | zero => simp [step,add,eq,put,d]
      | succ i =>
        simp only [step,add,r,ite_eq_left eq,d,ite_eq_right e,put,List.getElem?_cons_succ]
        exact h b i (by omega)
  · exact (congrArg pack start).symm ▸ front d (M.read c) r

theorem finite_path (c : Config V A) {w : Window A} {n : Nat} (h : Covers n w c.2) :
    ∃ t, Path (stacks A) (M.graph ports).give (M.graph ports).take (M.events c n) (pack w) t := by
  induction n generalizing c w with
  | zero => exact ⟨_,.refl _⟩
  | succ n ih =>
    obtain ⟨u,b,p⟩ := M.window_step ports c h
    obtain ⟨t,q⟩ := ih (M.step c) b
    exact ⟨t,_,p,q⟩

theorem route (all : ∀ e, e ∈ ports) (c : Config V A) (n : Nat) :
    LongPath.Route (M.graph ports) c.1 (M.events c n) (M.run c n).1 := by
  induction n generalizing c with
  | zero => exact .nil _
  | succ n ih =>
    exact .cons (e := (c.1,M.read c)) (List.mem_filter.mpr ⟨all _,decide_eq_true rfl⟩)
      (ih (M.step c))

theorem long (all : ∀ e, e ∈ ports) (c : Config V A) : Long (stacks A) (M.graph ports) := by
  intro n
  obtain ⟨w,h⟩ := window n c.2
  obtain ⟨t,p⟩ := M.finite_path ports c h
  exact ⟨_,_,_,_,_,M.events_length c n,M.route ports all c n,p⟩

end Machine
end TLCA12.Offset.Aperiodic
