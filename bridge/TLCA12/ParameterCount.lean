import TLCA12.ParameterDiagonal

/-! Free positions are typed variables, counted with multiplicity even
when several entries have the same kind. We only bound the kinds in K. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

def slots : (K : List Kind) → List (Slot K)
  | [] => []
  | k :: K => ⟨k,.top⟩ :: (slots K).map (fun x => ⟨x.1,.old x.2⟩)

theorem slots_length (K : List Kind) : (slots K).length = K.length := by
  induction K with
  | nil => rfl
  | cons k K ih => simp only [slots,List.length_cons,List.length_map,ih]

theorem slots_all (x : Slot K) : x ∈ slots K := by
  obtain ⟨k,x⟩ := x
  induction K with
  | nil => cases x
  | cons j K ih =>
    cases x with
    | top => exact List.mem_cons_self
    | old z => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨k,z⟩,ih z,rfl⟩)

theorem count_le {d : Nat} (u : Fin d → Slot K)
    (sep : ∀ i j, i.val < j.val → u i ≠ u j) : d ≤ K.length := by
  have nd : ((List.finRange d).map u).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange d)
    intro i j ne eq
    rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with l|l
    · exact sep i j l eq
    · exact sep j i l eq.symm
  have sub : (List.finRange d).map u ⊆ slots K := fun x _ => slots_all x
  simpa only [List.length_map,List.length_finRange,slots_length] using
    nd.length_le_of_subset sub

def trace (s t : KSub K K) (A : Ty K) : Grid :=
  fun p q => value (walk s t A p q)

def response (s t : KSub K K) (x : Option (Slot K)) : Grid :=
  fun p q => source x (env s t p q (zeros K))

theorem represent (lo : Bounded 1 K) (h : Commute s t)
    (A : Ty K) (d i : Nat) :
    ∃ x, Represent (trace s t A) d i (response s t x) := by
  obtain ⟨x,c,n,w⟩ := capacity lo h (walk s t A i (d-i))
  refine ⟨x,c,n,?_⟩
  intro p q hp hq
  unfold trace response
  rw [← value_conv (walk_walk h A i (d-i) p q),value,eval_walk]
  exact w p q hp hq

/-- A unit gain on a sufficiently late diagonal forces a full set of
distinct context positions. There is no bound on internal kinds. -/
theorem unit_bound (lo : Bounded 1 K) (h : Commute s t)
    {A : Ty K} {d : Nat} (u : Jump (trace s t A) d 0 1) : d ≤ K.length := by
  have pick (i : Fin d) : ∃ x : Slot K, Represent (trace s t A) d i.val
      (response s t (some x)) := by
    obtain ⟨_|x,e⟩ := represent lo h A d i.val
    · exact (Represent.ne_zero u e).elim
    · exact ⟨x,e⟩
  obtain ⟨x,e⟩ := Classical.axiomOfChoice pick
  apply count_le x
  intro i j lt eq
  exact Represent.same u lt (e i) (eq.symm ▸ e j)

end TLCA12.Offset.Pattern.Parameter
