import FrontierResearch.Lowering.MonomorphicObservation

/-! A finite state is the index of an observed subtree. The extra index
covers every tree outside the finite list. A transition looks up both children.
No bound on the depth or number of observed inputs is fixed in advance. -/
namespace FrontierResearch.Lowering.TreeStates

open Problem5 Problem5.Omega MonomorphicObservation

def subtrees : Ty → List Ty
  | .arr a b => .arr a b :: (subtrees a ++ subtrees b)
  | t => [t]

private theorem root_mem (t : Ty) : t ∈ subtrees t := by
  cases t <;> simp [subtrees]

def stock (trees : Fin n → Ty) : List Ty := (List.ofFn trees).flatMap subtrees

theorem covers (trees : Fin n → Ty) (i : Fin n) (h : t ∈ subtrees (trees i)) :
    t ∈ stock trees :=
  List.mem_flatMap.mpr ⟨trees i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

def index (pool : List Ty) (t : Ty) : Fin (pool.length + 1) :=
  ⟨pool.idxOf t, Nat.lt_succ_of_le List.idxOf_le_length⟩

/-- A foreign leaf is used only when a requested state is the extra index. -/
def treeAt (pool : List Ty) (i : Fin (pool.length + 1)) : Ty :=
  pool[i.val]?.getD (.var 1)

theorem treeAt_index (h : t ∈ pool) : treeAt pool (index pool t) = t := by
  have hi := List.idxOf_lt_length_iff.mpr h
  simp only [treeAt, index, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_idxOf hi]

def branch (pool : List Ty) (i j : Fin (pool.length + 1)) : Fin (pool.length + 1) :=
  index pool (.arr (treeAt pool i) (treeAt pool j))

/-- Evaluate the binary tree in any finite algebra. On arrow trees the
only leaf case is the single bound input. -/
def fold (leaf : α) (join : α → α → α) : Ty → α
  | .arr a b => join (fold leaf join a) (fold leaf join b)
  | _ => leaf

theorem fold_index (ht : ArrowTree t) (pool : List Ty)
    (inside : ∀ x ∈ subtrees t, x ∈ pool) :
    fold (index pool (.var 0)) (branch pool) t = index pool t := by
  induction ht with
  | var => rfl
  | @arr a b ha hb ia ib =>
    have left (x) (hx : x ∈ subtrees a) := inside x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have right (x) (hx : x ∈ subtrees b) := inside x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    simp only [fold, ia left, ib right, branch, treeAt_index (left a (root_mem a)),
      treeAt_index (right b (root_mem b))]

/-- Select the output attached to the first occurrence of the recovered
tree. The fallback applies only to states with no output in this family. -/
def output (trees answers : Fin n → Ty) (pool : List Ty) (i : Fin (pool.length+1)) : Ty :=
  let pos := (List.ofFn trees).idxOf (treeAt pool i)
  if h : pos < n then answers ⟨pos, h⟩ else .all .star (.var 0)

theorem output_kind (trees answers : Fin n → Ty) (pool : List Ty) (i : Fin (pool.length+1))
    (hk : ∀ j, HasKind d (answers j) .star) : HasKind d (output trees answers pool i) .star := by
  unfold output
  dsimp only
  split
  · exact hk _
  · exact .all (.var rfl)

/-- Repeated inputs are supported whenever their requested outputs
convert. Syntactic equality of outputs is unnecessary. -/
theorem output_at (trees answers : Fin n → Ty)
    (agree : ∀ i j, trees i = trees j → Conv (answers i) (answers j)) (i : Fin n) :
    Conv (output trees answers (stock trees) (index (stock trees) (trees i))) (answers i) := by
  have recover := treeAt_index (covers trees i (root_mem (trees i)))
  have hm : trees i ∈ List.ofFn trees := List.mem_ofFn.mpr ⟨i, rfl⟩
  have bound := List.idxOf_lt_length_iff.mpr hm
  have limit : (List.ofFn trees).idxOf (trees i) < n := by simpa using bound
  unfold output
  simp only [recover, dif_pos limit]
  apply agree
  simpa only [List.getElem_ofFn] using List.getElem_idxOf bound

end FrontierResearch.Lowering.TreeStates
