import TLCA12.PairShapeRealize
import TLCA12.AdapterCriterion

/-! For two compatible words count one letter in each nonempty
residual after their common prefix. The residuals have disjoint
alphabets, even when letters in the common prefix are repeated. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {X E V : Type} {G : Diagram V E X} {D : Alphabet X}
  {a b u v w x y : List X} {f : X → Option Bool}

theorem count_append (f : X → Option Bool) (i : Bool) (u v : List X) :
    count f i (u ++ v) = count f i u + count f i v := by
  induction u with
  | nil => simp [count]
  | cons z u ih =>
    simp only [List.cons_append,count,ih]
    split <;> omega

theorem count_same (f : X → Option Bool) (i : Bool) (eq : Same D u v) :
    count f i u = count f i v := by
  induction eq with
  | refl => rfl
  | cons _ ih => simp only [count,ih]
  | trans _ _ ih jh => exact ih.trans jh
  | swap =>
    simp only [count]
    split <;> split <;> rfl

theorem count_zero (i : Bool) (h : ∀ z ∈ w, f z ≠ some i) : count f i w = 0 := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [count,ite_eq_right (h z List.mem_cons_self)]
    exact ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem))

theorem difference (same : Adapter.Uniform G a b) (ha : Same D a (w ++ x))
    (hb : Same D b (w ++ y))
    (l : ∀ z ∈ y, f z ≠ some false) (q : ∀ z ∈ x, f z ≠ some true) :
    Difference G f (count f false x) (count f true y) := by
  intro e
  rw [same.give,same.take]
  simp only [count_same f false ha,count_same f true ha,count_same f false hb,
    count_same f true hb,count_append,count_zero _ l,count_zero _ q]
  omega

variable [DecidableEq X]

theorem single (same : Adapter.Uniform G a b) (eq : Same D b (a ++ y)) (ne : y ≠ []) :
    ∃ f n, Difference G f 0 (n+1) := by
  cases y with
  | nil => contradiction
  | cons z y =>
    let f := fun i => if i = z then some true else none
    have h := difference (f := f) same (x := []) (w := a)
      (by rw [List.append_nil]; exact .refl _) eq (by intro i _; simp [f]) (by simp)
    refine ⟨f,count f true y,?_⟩
    simpa only [count,show f z = some true from ite_eq_left rfl,ite_true] using h

theorem both (same : Adapter.Uniform G a b) (ha : Same D a (w ++ x))
    (hb : Same D b (w ++ y)) (ind : Apart D x y) (nx : x ≠ []) (ny : y ≠ []) :
    ∃ f m n, Difference G f (m+1) (n+1) := by
  cases x with
  | nil => contradiction
  | cons z x =>
    cases y with
    | nil => contradiction
    | cons k y =>
      let f := fun i => if i = z then some false else if i = k then some true else none
      have far (i) (hi : i ∈ k::y) : i ≠ z := by
        rintro rfl
        exact ind _ List.mem_cons_self _ hi (D.same _)
      have h := difference (f := f) same ha hb (by
        intro i hi
        simp [f,far i hi]) (by
        intro i hi
        have diff : i ≠ k := by
          rintro rfl
          exact ind _ hi _ List.mem_cons_self (D.same _)
        simp [f,diff])
      refine ⟨f,count f false x,count f true y,?_⟩
      have l : f z = some false := by simp [f]
      have q : f k = some true := by simp [f,far _ List.mem_cons_self]
      simpa only [count,l,q,ite_true] using h

end TLCA12.Offset.PairShape
