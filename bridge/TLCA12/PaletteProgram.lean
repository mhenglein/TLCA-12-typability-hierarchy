import TLCA12.AdapterNetwork

/-! One polymorphic function per group of simultaneous definitions.
A call is indexed by a group and a color. It may use projections from
previous calls. An unconstrained position receives the external variable. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Fold Adapter

abbrev Site (C : Type) (b : Nat) := Fin b × C
abbrev Wiring (C : Type) (b k n : Nat) := Site C b → Fin k → Option (Site C b × Fin n)

variable {C X : Type} {D : Alphabet X} {b k n r : Nat} {K : List Kind}
  {w : Wiring C b k n} {z y : Site C b} {past todo : List (Site C b)}

def deps (w : Wiring C b k n) (z : Site C b) :=
  ((List.ofFn (w z)).filterMap id).map Prod.fst

theorem dependency : y ∈ deps w z ↔ ∃ i j, w z i = some (y,j) := by
  constructor
  · intro h
    obtain ⟨⟨v,j⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,hx,e⟩ := List.mem_filterMap.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨i,j,e⟩
  · rintro ⟨i,j,e⟩
    exact List.mem_map.mpr ⟨(y,j),List.mem_filterMap.mpr
      ⟨w z i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩,rfl⟩

def Admits (D : Alphabet X) (r : Nat) (word : C → List X)
    (w : Wiring C b k n) (ts : Fin b → Fin n → Tm) :=
  ∃ (K : List Kind) (S : Action D r K) (U : Fin b → Fin k → Con K .star)
      (T : Fin b → Fin n → Con K .star),
    (∀ a i, (U a i).Fits r) ∧
    (∀ a j, Ranked r (List.ofFn (U a)) (ts a j) (T a j)) ∧
    ∀ z i y j, w z i = some (y,j) →
      Ranked r [S.run (word y.2) (T y.1 j)] (.var 0) (S.run (word z.2) (U z.1 i))

def context (past : List (Site C b)) (T : Site C b → Con K .star)
    (F : Fin b → Con K .star) (Z : Con K .star) :=
  past.map T ++ (List.ofFn F ++ [Z])

variable {T : Site C b → Con K .star} {F : Fin b → Con K .star} {Z : Con K .star}

theorem atFn (g : Fin b) : (context past T F Z)[past.length + g.val]? = some (F g) := by
  have h := shift (Γ := List.ofFn F ++ [Z]) (past.map T) g.val
  rw [List.length_map] at h
  refine h.trans ?_
  rw [List.getElem?_append_left (by simp)]
  exact Fold.get _ _

theorem atSpare : (context past T F Z)[past.length + b]? = some Z := by
  have h := shift (Γ := List.ofFn F ++ [Z]) (past.map T) b
  rw [List.length_map] at h
  refine h.trans ?_
  rw [List.getElem?_append_right (by simp),List.length_ofFn,Nat.sub_self]
  rfl

variable [DecidableEq C]

theorem atPast (hy : y ∈ past) : (context past T F Z)[past.idxOf y]? = some (T y) := by
  have lt := List.idxOf_lt_length_iff.mpr hy
  unfold context
  rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,
    List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

def arg (w : Wiring C b k n) (past : List (Site C b)) (z : Site C b) (i : Fin k) : Tm :=
  match w z i with
  | none => .var (past.length + b)
  | some (y,j) => project j.val (.var (past.idxOf y))

def call (w : Wiring C b k n) (past : List (Site C b)) (z : Site C b) : Tm :=
  .ap (.var (past.length + z.1.val)) (tuple (List.ofFn (arg w past z)))

def calls (w : Wiring C b k n) : List (Site C b) → List (Site C b) → Tm
  | past, [] => .var (past.length + b)
  | past, z::zs => .ap (.lam (calls w (z::past) zs)) (call w past z)

def source (k : Nat) (ts : Fin b → Fin n → Tm) (a : Fin b) : Tm :=
  (Tm.lam (body k (ts a))).ren (hide 0 1)

def program (w : Wiring C b k n) (ts : Fin b → Fin n → Tm) (todo : List (Site C b)) :=
  lets (List.ofFn (source k ts)) (calls w [] todo)

omit [DecidableEq C] in
theorem source_iff {ts : Fin b → Fin n → Tm} {g : Fin b} {A : Con K .star} :
    Ranked r [Z] (source k ts g) A ↔ Ranked r [] (.lam (body k (ts g))) A :=
  Fold.restrict (Γ := [Z]) (Δ := [])

end TLCA12.Offset.Palette
