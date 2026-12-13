import TLCA12.LongPathWindow

/-! Choose uniform costs on the finite diagram. The alphabet
itself need not be finite. Charge each letter for the depth of
the constructor substitution assigned to it. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Network Scheme Spine Cost

variable {V E X : Type} {G : Diagram V E X} {K : List Kind}
  {D : Alphabet X} {r j H q L : Nat} {S : Action D r K}
  {A : V → Con K .star} {B : E → Con K .star}

theorem finiteBound {P : V → Nat → Prop} (fin : FiniteGraph V)
    (mon : ∀ v i k, P v i → i ≤ k → P v k)
    (each : ∀ v, ∃ i, P v i) : ∃ k, ∀ v, P v k := by
  obtain ⟨vs,nd,all⟩ := fin
  suffices ∃ k, ∀ v ∈ vs, P v k by
    obtain ⟨k,h⟩ := this
    exact ⟨k,fun v => h v (all v)⟩
  clear all nd
  induction vs with
  | nil => exact ⟨0,by simp⟩
  | cons v vs ih =>
    obtain ⟨i,u⟩ := each v
    obtain ⟨k,h⟩ := ih
    refine ⟨max i k,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact mon _ _ _ u (Nat.le_max_left ..)
    · exact mon _ _ _ (h w mem) (Nat.le_max_right ..)

structure Budget (G : Diagram V E X) (S : Action D r K)
    (A : V → Con K .star) (B : E → Con K .star) (j H q L : Nat) : Prop where
  vertex : ∀ v, Proof r H q ((G.slots v).map B) (labels G.d j v) (A v)
  port : ∀ e, Proof r H q [S.run (G.give e) (A (G.src e))] (.var 0) (S.run (G.take e) (B e))
  arity : ∀ v, charge q ((G.slots v).length+2) 1 ≤ L

theorem budget (fin : FiniteGraph V) (ports : FiniteGraph E)
    (h : Realizes G (fun v => some (labels G.d j v)) S A B) :
    ∃ H q L, Budget G S A B j H q L := by
  obtain ⟨a,vh⟩ := finiteBound
    (P := fun v b => Proof r b b ((G.slots v).map B) (labels G.d j v) (A v))
    fin (fun _ _ _ p l => p.weaken l l) (by
      intro v
      obtain ⟨h,q,p⟩ := adequate.mp (h.term v _ rfl)
      exact ⟨max h q,p.weaken (Nat.le_max_left ..) (Nat.le_max_right ..)⟩)
  obtain ⟨b,eh⟩ := finiteBound
    (P := fun e b => Proof r b b [S.run (G.give e) (A (G.src e))] (.var 0) (S.run (G.take e) (B e)))
    ports (fun _ _ _ p l => p.weaken l l) (by
      intro e
      obtain ⟨h,q,p⟩ := adequate.mp (h.edge e)
      exact ⟨max h q,p.weaken (Nat.le_max_left ..) (Nat.le_max_right ..)⟩)
  let k := max a b
  obtain ⟨L,c⟩ := finiteBound
    (P := fun v l => charge k ((G.slots v).length+2) 1 ≤ l)
    fin (fun _ _ _ => Nat.le_trans) (fun _ => ⟨_,Nat.le_refl _⟩)
  exact ⟨k,k,L,fun v => (vh v).weaken (Nat.le_max_left ..) (Nat.le_max_left ..),
    fun e => (eh e).weaken (Nat.le_max_right ..) (Nat.le_max_right ..),c⟩

def mass (w : X → Nat) (s : List X) := (s.map w).sum

theorem weights (S : Action D r K) : ∃ w : X → Nat, ∀ x, Shallow (w x) (S.op x) := by
  have h (x : X) : ∃ n, Shallow n (S.op x) := sub_bound _
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩

variable {w : X → Nat}

theorem actProof {Γ : OCtx K} {t : Tm} {U : Con K .star}
    (h : Proof r H q Γ t U) (hw : ∀ x, Shallow (w x) (S.op x)) (s : List X) :
    Proof r (H + mass w s) q (Γ.map (S.run s)) t (S.run s U) := by
  induction s generalizing H Γ U with
  | nil => simpa [mass,Action.run] using h
  | cons a s ih =>
    have z := ih (h.sub (S.fits a) (hw a))
    simpa only [mass,List.map_cons,List.sum_cons,Action.run,List.map_map,
      Function.comp_def,Nat.add_assoc] using z

end TLCA12.Offset.LongPath
