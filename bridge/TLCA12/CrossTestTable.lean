import TLCA12.CrossTestIndex

/-! One common action. The left coordinates evolve by inverse images
on the chosen walk and use ordinary preimages at all other ports. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape.Probe

def requests (p q : List E) :=
  (tails p).map (left p q) ++ (tails q).map forward

def Roots (D : Alphabet X) (G : Diagram V E X) (p q : List E) :=
  ∃ t, ends D G p t ∧ ends D G q t

structure Data (E : Type) (K : List Kind) where
  a : List E → Con K .star
  b : E → List E → Con K .star
  c : List E → Con K .star
  d : E → List E → Con K .star

structure Aligned (G : Diagram V E X) (p q : List E) (S : Action D 0 K) (T : Data E K) : Prop where
  fitA : ∀ h, (T.a h).Fits 0
  fitB : ∀ e h, (T.b e h).Fits 0
  fitC : ∀ h, (T.c h).Fits 0
  fitD : ∀ e h, (T.d e h).Fits 0
  startA : T.a [] = Fan.name K
  startC : T.c [] = dupTy K
  finish : T.a p = T.c q
  nextA : ∀ {e h}, e::h ∈ tails p → T.b e h = T.a (e::h)
  nextC : ∀ e h, T.d e h = T.c (e::h)
  wireA : ∀ h ∈ tails p, ∀ e, S.run (G.take e) (T.b e h) = S.run (G.give e) (T.a h)
  wireC : ∀ h ∈ tails q, ∀ e, S.run (G.take e) (T.d e h) = S.run (G.give e) (T.c h)

theorem empty_mem (p : List E) : [] ∈ tails p := by
  induction p with
  | nil => simp [tails]
  | cons _ p ih => exact List.mem_cons_of_mem _ ih

theorem make [DecidableEq E] [DecidableEq X] (fin : FiniteInputs G) (dis : ¬ Roots D G p q) :
    ∃ (K : List Kind) (S : Action D 0 K) (T : Data E K), Aligned G p q S T := by
  have la {h} (hp : h ∈ tails p) : left p q h ∈ requests p q :=
    List.mem_append_left _ (List.mem_map.mpr ⟨h,hp,rfl⟩)
  have rc {h} (hq : h ∈ tails q) : forward h ∈ requests p q :=
    List.mem_append_right _ (List.mem_map.mpr ⟨h,hq,rfl⟩)
  obtain ⟨K,S,P,g⟩ := WalkTest.table D (mixed G p) (requests p q) (finite fin p)
  let B (e : E) (h : List E) :=
    if e::h ∈ tails p then left p q (e::h) else Sum.inl e :: left p q h
  refine ⟨K,S,⟨fun h => P (left p q h),fun e h => P (B e h),
    fun h => P (forward h),fun e h => P (forward (e::h))⟩,?_,?_,?_,?_,?_,g.base,?_,?_,?_,?_,?_⟩
  · exact fun _ => g.fit _
  · exact fun _ _ => g.fit _
  · exact fun _ => g.fit _
  · exact fun _ _ => g.fit _
  · apply g.dead _ (la (empty_mem p))
    rw [initial]
    exact fun t h => dis (intersection.mp ⟨t,h⟩)
  · exact congrArg P (final p q)
  · intro e h mem
    exact congrArg P (ite_eq_left mem)
  · exact fun _ _ => rfl
  · intro h hp e
    change S.run (G.take e) (P (B e h)) = S.run (G.give e) (P (left p q h))
    unfold B
    split
    · rename_i mem
      have rev := (g.link _ (la mem) (Sum.inr e)).symm
      rw [show (mixed G p).take (.inr e) = G.give e from ite_eq_left (inWalk mem)] at rev
      rw [undo_one mem]
      exact rev
    · exact g.link _ (la hp) (.inl e)
  · exact fun h hq e => g.link _ (rc hq) (.inl e)

end TLCA12.Offset.CrossTest
