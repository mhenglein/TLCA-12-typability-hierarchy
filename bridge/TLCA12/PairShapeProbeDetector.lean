import TLCA12.PairShapeProbeResidual

/-! A single monitor accepts all extensions of w and rejects
precisely the words with no common extension with w. Transitions
commute as functions, before any conversion of constructor terms. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

open Adapter

private def State (D : Alphabet X) (w : List X) :=
  { L : List X → Prop // ∃ u, L = language D w u }

variable {w u : List X}

private def atWord (D : Alphabet X) (w u : List X) : State D w :=
  ⟨language D w u,u,rfl⟩

private theorem enumerate [DecidableEq X] (D : Alphabet X) (w : List X) :
    ∃ qs : List (State D w), ∀ q, q ∈ qs := by
  classical
  let f (L : List X → Prop) : State D w :=
    if h : ∃ u, L = language D w u then ⟨L,h⟩ else atWord D w []
  refine ⟨(states D w).map f,?_⟩
  rintro ⟨L,u,rfl⟩
  refine List.mem_map.mpr ⟨_,finite D w u,?_⟩
  exact dite_eq_left (show ∃ t, language D w u = language D w t from ⟨u,rfl⟩)

private def move (q : State D w) (a : X) : State D w :=
  ⟨fun t => q.val (a :: t),by
    obtain ⟨u,h⟩ := q.property
    refine ⟨u ++ [a],?_⟩
    funext t
    simp only [h,language,List.append_assoc,List.singleton_append]⟩

private theorem stable {u v : List X} (h : Same D u v) :
    Divides D w u ↔ Divides D w v :=
  ⟨fun ⟨t,e⟩ => ⟨t,h.symm.trans e⟩,fun ⟨t,e⟩ => ⟨t,h.trans e⟩⟩

private theorem swap (q : State D w) (a b : X) (h : ¬ D.dep a b) :
    move (move q a) b = move (move q b) a := by
  obtain ⟨u,e⟩ := q.property
  apply Subtype.ext
  funext t
  change q.val (a::b::t) = q.val (b::a::t)
  rw [e]
  exact propext (stable ((Same.swap h).pre u))

private theorem along (u v : List X) :
    v.foldl move (atWord D w u) = atWord D w (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih =>
    have e : move (atWord D w u) a = atWord D w (u ++ [a]) := by
      apply Subtype.ext
      funext s
      simp [move,atWord,language]
    rw [List.foldl_cons,e,ih]
    simp

theorem detector [DecidableEq X] (D : Alphabet X) (w : List X) :
    ∃ M : Detector D, (∀ u, M.yes (M.run u) ↔ Divides D w u) ∧
      ∀ u, M.no (M.run u) ↔ ¬ Compatible D u w := by
  obtain ⟨qs,all⟩ := enumerate D w
  have yes (q : State D w) (a : X) (h : q.val []) : (move q a).val [] := by
    obtain ⟨u,e⟩ := q.property
    change q.val [a]
    rw [e] at h ⊢
    obtain ⟨t,ht⟩ := h
    rw [List.append_nil] at ht
    exact ⟨t ++ [a],by simpa only [List.append_assoc] using ht.post [a]⟩
  let M : Detector D := ⟨State D w,qs,all,atWord D w [],move,swap,
    fun q => q.val [],fun q => ∀ t, ¬ q.val t,fun _ h n => n [] h,yes,
    fun _ a n t => n (a::t)⟩
  have run (u) : M.run u = atWord D w u := by
    change u.foldl move (atWord D w []) = atWord D w u
    simpa only [List.nil_append] using (along (w := w) (D := D) [] u)
  refine ⟨M,fun u => ?_,fun u => ?_⟩ <;> rw [run]
  · change language D w u [] ↔ _
    simp only [language,List.append_nil]
  · change (∀ t, ¬ language D w u t) ↔ _
    constructor
    · intro n ok
      obtain ⟨x,y,e,_⟩ := Return.join ok
      exact n x ⟨y,e⟩
    · rintro n t ⟨s,e⟩
      exact n (Return.overlap e)

end TLCA12.Offset.PairShape.Probe
