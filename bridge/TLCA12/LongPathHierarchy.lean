import TLCA12.LongPathPositive
import TLCA12.LongPathGrowth
import TLCA12.LongPathShort

/-! Arbitrarily long feasible walks force every positive least
order. The normal programs do not depend on the chosen walks,
the substitutions, or even the words. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Scheme Network Return Spine Cost Fold

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X}
  {D : Alphabet X} {r j : Nat}

/-- Even a single feasible walk of length n+1 imposes a cost.
Here k bounds each giving and taking word in substitution depth. -/
theorem finiteCost {K : List Kind} {S : Action D r K} {A : V → Con K .star}
    {B : E → Con K .star} {H q L k n : Nat} {w : X → Nat}
    {v z : V} {es : List E} {s t : List X}
    (b : Budget G S A B j H q L) (hw : ∀ x, Shallow (w x) (S.op x))
    (d : ∀ e, mass w (G.give e) ≤ k ∧ mass w (G.take e) ≤ k)
    (size : es.length = n+1) (walk : Route G v es z)
    (path : Path D G.give G.take es s t) :
    Done r j q ((L+1)*(H+(k+k))+(L+1)*(k+k)*n) n := by
  obtain ⟨s,t,start,run⟩ := short_weight w (fun e => (d e).1) path
  let M := (k+k)*(n+1)
  have room : mass w s + k*es.length ≤ M := by
    unfold M
    rw [Nat.add_mul,← size]
    exact Nat.add_le_add_right start _
  obtain ⟨W,⟨c⟩⟩ := observe b hw v (show mass w s ≤ M by omega)
  have init : Track r j q (cap L H M) 0 (S.run s (A v)) W :=
    ⟨c.domain,c.last,c.fits,c.source,by simpa using c.cost,c.finish⟩
  have p := follow b hw (fun e => (d e).2) (fun _ _ => same_weight w)
    walk run room init (by intro e; simp [e] at size)
  rw [Nat.zero_add,size,Nat.add_sub_cancel] at p
  have eq : cap L H M = (L+1)*(H+(k+k))+(L+1)*(k+k)*n := by
    unfold cap M
    rw [Nat.mul_succ, Nat.add_comm ((k+k)*n), ← Nat.add_assoc,
      Nat.mul_add (L+1),Nat.mul_assoc]
  rwa [eq] at p

theorem lower (fin : FiniteGraph V) (ports : FiniteGraph E) (many : Long D G)
    (h : At D r G (fun v => some (labels G.d j v))) : j < r := by
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨K,S,A,B,h⟩ := h
  obtain ⟨H,q,L,b⟩ := budget fin ports h
  obtain ⟨w,hw⟩ := weights S
  obtain ⟨k,d⟩ := finiteBound
    (P := fun e k => mass w (G.give e) ≤ k ∧ mass w (G.take e) ≤ k)
    ports (fun _ _ _ u m => ⟨Nat.le_trans u.1 m,Nat.le_trans u.2 m⟩)
    (fun e => ⟨_,Nat.le_max_left ..,Nat.le_max_right ..⟩)
  apply impossible (q := q) le ((L+1)*(H+(k+k))) ((L+1)*(k+k))
  intro n
  obtain ⟨v,z,es,_,_,size,walk,path⟩ := many (n+1)
  exact finiteCost b hw d size walk path

theorem hierarchy (fin : FiniteGraph V) (ports : FiniteGraph E) (many : Long D G) (j : Nat) :
    (∀ v, (labels G.d j v).Normal) ∧ Threshold D G j (labels G.d j) := by
  refine ⟨fun _ => normal _ _,fun R between i => ⟨?_,?_⟩⟩
  · intro h
    exact lower fin ports many (between.2 h)
  · intro hi
    exact between.1 ((upper G.d j).mono hi)

theorem obstruct {R : Requirement V} (fin : FiniteGraph V) (ports : FiniteGraph E)
    (many : Long D G) (between : Between D G R) (i : Nat) :
    ¬ NormalLowers R i := by
  obtain ⟨n,h⟩ := hierarchy fin ports many i
  intro desc
  exact Nat.lt_irrefl i ((h _ between i).mp (desc _ n ⟨i+1,(h _ between _).mpr (Nat.lt_succ_self _)⟩))

end TLCA12.Offset.LongPath
