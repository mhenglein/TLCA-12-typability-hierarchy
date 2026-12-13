import TLCA12.OffsetFan

/-! An ordered composition tree of arbitrary finite arity and depth.
The shape, substitutions and actual program labels are separate data. -/
namespace TLCA12.Offset.Composition
open FomegaCollapse Scheme
variable {X : Type} {r : Nat} {K : List Kind} {D : Alphabet X}

inductive Shape (X : Type) where
  | node {n : Nat} (word : Fin n → List X) (child : Fin n → Shape X)

inductive Program where
  | node {n : Nat} (body : Tm) (child : Fin n → Program)

def Shape.words : Shape X → List (List X)
  | .node w t => [] :: (List.ofFn fun i => (t i).words.map (w i ++ ·)).flatten

def Program.value : Program → Tm
  | @node n m t => m.sub fun i => if h : i < n then (t ⟨i,h⟩).value else .var i

def Program.normal : Program → Prop
  | .node m t => m.Normal ∧ ∀ i, (t i).normal

inductive Typed (S : Action D r K) : Shape X → Program → Con K .star → Prop where
  | node {n : Nat} {w : Fin n → List X} {t : Fin n → Shape X}
      {B : Fin n → Con K .star} {m : Tm} {A : Con K .star} {p : Fin n → Program} :
      Ranked r (List.ofFn B) m A → (∀ i, (B i).Fits r) →
      (∀ i, Typed S (t i) (p i) (S.run (w i) (B i))) →
      Typed S (.node w t) (.node m p) A

def Checks (D : Alphabet X) (r : Nat) (t : Shape X) (p : Program) :=
  ∃ (K : List Kind) (S : Action D r K) (A : Con K .star), Typed S t p A

def Ordinary (D : Alphabet X) (r : Nat) (t : Shape X) (p : Program) :=
  ∃ (K : List Kind) (A : Con K .star), Typed (.idle D r K) t p A

variable {n : Nat} {w : Fin n → List X} {t : Fin n → Shape X}
  {a b c z : List X} {U : Shape X} {p : Program} {A : Con K .star}

theorem words_node : a ∈ (Shape.node w t).words ↔
    a = [] ∨ ∃ i, ∃ u ∈ (t i).words, w i ++ u = a := by
  simp only [Shape.words,List.mem_cons,List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro (e | ⟨_,⟨i,rfl⟩,f⟩)
    · exact .inl e
    · exact .inr ⟨i,List.mem_map.mp f⟩
  · rintro (e | ⟨i,u,hu,e⟩)
    · exact .inl e
    · exact .inr ⟨_,⟨i,rfl⟩,List.mem_map.mpr ⟨u,hu,e⟩⟩

theorem nil_word (U : Shape X) : [] ∈ U.words := by
  cases U
  exact words_node.mpr (.inl rfl)

theorem cut (h : Typed (.idle D r K) U p A) : Ranked r [] p.value A := by
  induction h with
  | @node n w t B m A p client _ _ ih =>
    rw [Program.value]
    apply client.cut
    intro i C get _
    rw [List.getElem?_ofFn] at get
    split at get
    next hi =>
      cases get
      simpa only [dite_eq_left hi, Action.idle_run] using ih ⟨i,hi⟩
    next => contradiction

theorem Typed.conv {S : Action D r K} (h : Typed S U p A) {B : Con K .star}
    (eq : A.Conv B) (fit : B.Fits r) : Typed S U p B := by
  cases h with
  | node client f sub => exact .node (client.conv eq fit) f sub

variable [DecidableEq X]

private theorem equiv (h : ∀ a b, D.dep a b → watch a b c = watch a b z) : Same D c z := by
  have rel : Compatible D c z := by
    intro a b d
    rw [h _ _ d]
    exact Or.inl ⟨[],List.append_nil _⟩
  obtain ⟨q,x,y,left,right,ind⟩ := factor rel
  have eq (i : X) : watch i i x = watch i i y := by
    have e := h i i (D.same i)
    rw [left.watch_eq (D.same i),right.watch_eq (D.same i)] at e
    simpa only [watch,List.filter_append,List.append_cancel_left_eq] using e
  have void {u v : List X} (sep : Apart D u v)
      (f : ∀ i, watch i i u = watch i i v) : u = [] := by
    cases u with
    | nil => rfl
    | cons a u =>
      have hv : a ∈ watch a a v := by rw [← f]; simp [watch]
      exact (sep a List.mem_cons_self a (List.mem_filter.mp hv).1 (D.same a)).elim
  have l := void ind eq
  have g := void (u := y) (v := x)
    (fun i hi j hj edge => ind j hj i hi (D.flip edge)) (fun i => (eq i).symm)
  rw [l] at left
  rw [g] at right
  exact left.trans right.symm

theorem cancel (h : Same D (a ++ b) (a ++ c)) : Same D b c := by
  apply equiv
  intro i j d
  simpa only [watch,List.filter_append,List.append_cancel_left_eq] using h.watch_eq d

def Extends (D : Alphabet X) (U : Shape X) (z : List X) :=
  ∀ u ∈ U.words, ∃ b, Same D (u ++ b) z

private theorem down (h : Extends D (.node w t) z) (i : Fin n) :
    ∃ a, Same D (w i ++ a) z ∧ Extends D (t i) a := by
  obtain ⟨a,f⟩ := h _ (words_node.mpr (.inr ⟨i,[],nil_word _,List.append_nil _⟩))
  refine ⟨a,f,fun u hu => ?_⟩
  obtain ⟨b,g⟩ := h _ (words_node.mpr (.inr ⟨i,u,hu,rfl⟩))
  rw [List.append_assoc] at g
  exact ⟨b,cancel (g.trans f.symm)⟩

/-- Keep every raw component and make all edge actions trivial.
The new root type is a specified instance of the old one. -/
theorem specialize {S : Action D r K} (h : Typed S U p A) (hz : Extends D U z) :
    Typed (.idle D r K) U p (S.run z A) := by
  induction h generalizing z with
  | @node n w t B m A p client fit _ ih =>
    have g := client.sub _ (S.bound z)
    rw [List.map_ofFn,Action.seq_eq] at g
    refine .node (B := fun i => S.run z (B i)) ?_ (fun i => S.fit _ (fit i)) ?_
    · simpa only [Function.comp_def,Action.seq_eq] using g
    intro i
    obtain ⟨b,e,ok⟩ := down hz i
    have term := ih i ok
    rw [Action.idle_run]
    rw [← S.apply_append] at term
    exact term.conv (S.congr e _) (S.fit _ (fit i))

end TLCA12.Offset.Composition
