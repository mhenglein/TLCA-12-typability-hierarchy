import TLCA12.LongPathBudget

/-! No vertex need be revisited periodically. A route records
actual occurrences, from supplier to consumer, in forward order. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Scheme Network Return Spine Cost

variable {V E X : Type} {G : Diagram V E X} {K : List Kind}
  {D : Alphabet X} {r j H q L M : Nat} {S : Action D r K}
  {A : V → Con K .star} {B : E → Con K .star}
  {w : X → Nat} {s t : List X} {e : E}

inductive Route (G : Diagram V E X) : V → List E → V → Prop
  | nil (v : V) : Route G v [] v
  | cons {v z : V} {e : E} {es : List E} :
    e ∈ G.slots v → Route G v es z → Route G (G.src e) (e::es) z

def Long (D : Alphabet X) (G : Diagram V E X) :=
  ∀ n : Nat, ∃ v z es s t, es.length = n ∧ Route G v es z ∧ Path D G.give G.take es s t

def cap (L H M : Nat) := (L+1)*(H+M)

theorem observe (h : Budget G S A B j H q L) (hw : ∀ x, Shallow (w x) (S.op x))
    (v : V) (small : mass w t ≤ M) :
    ∃ W, Nonempty (Window r j q (cap L H M)
      ((G.slots v).map (fun e => S.run t (B e))) (S.run t (A v)) W) := by
  have z := actProof (h.vertex v) hw t
  simp only [labels,Diagram.d,List.length_map,List.map_map,Function.comp_def] at z
  apply openNode (Γ := (G.slots v).map (fun e => S.run t (B e)))
  · simpa only [List.length_map] using z
  · rw [List.length_map,scale]
    exact Nat.mul_le_mul (Nat.le.step (h.arity v)) (Nat.add_le_add_left small _)

/-- Account only for the common suffix of this step. The edge
typing already includes both endpoint substitutions. -/
theorem through [DecidableEq X] {W : List Kind} {P : Con W .star}
    (h : Budget G S A B j H q L) (hw : ∀ x, Shallow (w x) (S.op x))
    (a : List X) (small : mass w a ≤ M)
    (hs : Same D s (G.give e ++ a)) (ht : Same D t (G.take e ++ a))
    (orig : Origin r P 0 (S.run s (A (G.src e)))) :
    Origin r P (q * cap L H M) (S.run t (B e)) := by
  have z := actProof (h.port e) hw a
  have x := orig.change (S.congr hs _)
  rw [S.apply_append] at x
  have y := z.lookupOrigin (i := 0) rfl x
  apply Origin.change _ (S.congr ht (B e)).symm
  rw [S.apply_append]
  apply y.widen
  rw [Nat.zero_add]
  apply Nat.mul_le_mul_left
  unfold cap
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add_left small _) (Nat.le_add_left ..)

end TLCA12.Offset.LongPath
