import TLCA12.CyclicRoute
import TLCA12.CyclicChoice
import TLCA12.MinBound

/-! A growing circuit has a literal solution in System F. One active
letter adds one argument to a right spine. In an ordinary solution the
number of new binders would instead have to accumulate along the circuit. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Network Scheme Dual

variable {V E X : Type} {D : Alphabet X} {G : Diagram V E X} {a b : X}

theorem leastPair {P : V → Prop} (nonempty : ∃ v, P v) (x y : V → Nat) :
    ∃ v, P v ∧ ∀ u, P u → ¬ (x u < x v ∨ x u = x v ∧ y u < y v) := by
  classical
  apply Classical.byContradiction
  intro miss
  have impossibleAt (i : Nat) : ∀ v, P v → x v = i → False := by
    induction i using Nat.strongRecOn with
    | ind i outer =>
      have innerAt (j : Nat) : ∀ v, P v → x v = i → y v = j → False := by
        induction j using Nat.strongRecOn with
        | ind j inner =>
          intro v hv f g
          apply miss
          refine ⟨v,hv,?_⟩
          rintro u hu (low|⟨eq,lt⟩)
          · exact outer (x u) (by omega) u hu rfl
          · exact inner (y u) (by omega) u hu (eq.trans f) rfl
      exact fun v hv eq => innerAt (y v) v hv eq rfl
  obtain ⟨v,hv⟩ := nonempty
  exact impossibleAt (x v) v hv rfl

namespace Growth

private abbrev K := [Kind.star]

private def arrow : Nat → Con K .star
  | 0 => .var .top
  | n+1 => .arr (Fan.name K) (arrow n)

private theorem fits (n : Nat) : (arrow n).Fits 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact ⟨Fan.good _ _,ih⟩

private def shift : KSub K K
  | _, .top => arrow 1
  | _, .old x => nomatch x

private theorem incr (n : Nat) : (arrow n).sub shift = arrow (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [arrow,Con.sub,ih]
    rfl

private def delay : Nat → Nat → Tm
  | 0,i => .var i
  | m+1,i => .lam (delay m (i+1))

private theorem normal (m i : Nat) : (delay m i).Normal := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact ih (i+1)

private theorem path (m i : Nat) : MinBound.Left i m 0 (delay m i) := by
  induction m generalizing i with
  | zero => exact .here
  | succ m ih => exact .lam (ih (i+1))

private theorem typed {Γ : OCtx K} {i k : Nat} (h : Γ[i]? = some (arrow k)) (m : Nat) :
    Ranked 0 Γ (delay m i) (arrow (k+m)) := by
  induction m generalizing Γ i with
  | zero => exact .var h (fits k)
  | succ m ih =>
    change Ranked 0 Γ (.lam (delay m (i+1))) (.arr (Fan.name K) (arrow (k+m)))
    exact .lam (ih (i := i+1) h) (Fan.good _ _)

variable [DecidableEq X]

private def table (dep : D.dep a b) : Table D a b K where
  dep := dep
  base := by
    intro j x
    cases x with
    | top => exact Nat.le_refl _
    | old x => cases x
  act := {
    op := fun c => if c = a ∨ c = b then shift else KSub.identity
    fits := by
      intro c
      split
      · intro j x _
        cases x with
        | top => exact fits 1
        | old x => cases x
      · exact fun ⦃_⦄ _ h => h
    swap := by
      intro c d _ A
      split <;> split
      · exact .refl _
      all_goals simp only [Con.sub_id]; exact .refl _ }
  idle := fun _ h => ite_eq_right h

private theorem count (dep : D.dep a b) (u : List X) (n : Nat) :
    (table dep).act.run u (arrow n) = arrow (n + (watch a b u).length) := by
  induction u generalizing n with
  | nil => rfl
  | cons c u ih =>
    have front : watch a b (c::u) =
        if c = a ∨ c = b then c::watch a b u else watch a b u := by
      simp [watch,List.filter_cons]
    rw [Action.run,front]
    by_cases active : c = a ∨ c = b
    · have op : (table dep).act.op c = shift := ite_eq_left active
      rw [op,incr,ih,ite_eq_left active,List.length_cons]
      congr 1
      omega
    · rw [(table dep).idle c active,Con.sub_id,ih,ite_eq_right active]

private theorem bound (z : E → Nat) (es : List E) : ∃ N, ∀ e ∈ es, z e ≤ N := by
  induction es with
  | nil => exact ⟨0,by simp⟩
  | cons e es ih =>
    obtain ⟨N,h⟩ := ih
    exact ⟨max (z e) N,List.forall_mem_cons.mpr
      ⟨Nat.le_max_left ..,fun i hi => Nat.le_trans (h _ hi) (Nat.le_max_right ..)⟩⟩

theorem counter (fin : FiniteGraph V) (ports : FiniteGraph E) (dep : D.dep a b)
    (grow : Growing G (width a b G.give) (width a b G.take)) : Counter D G := by
  classical
  let p := width a b G.give
  let q := width a b G.take
  change Growing G p q at grow
  obtain ⟨l,t,P,nonempty,prev⟩ := grow
  obtain ⟨es,_,all⟩ := id ports
  obtain ⟨N,mx⟩ := bound (fun e => l (G.src e) + q e) es
  have cap (e) : l (G.src e) + q e ≤ N := mx e (all e)
  let len (e : E) := N - l (G.src e) + p e - q e
  let A (v : V) := if P v then arrow (N - l v) else Fan.name K
  let B (e : E) := if P (G.src e) then arrow (len e) else Fan.name K
  have out (v) : (A v).Fits 0 := by unfold A; split; exact fits _; exact Fan.good _ _
  have inp (e) : (B e).Fits 0 := by unfold B; split; exact fits _; exact Fan.good _ _
  have each (v) : ∃ m : Tm, m.Normal ∧ Ranked 0 ((G.slots v).map B) m (A v) ∧
      (P v → ∃ i u k, (G.d v)[i]? = some u ∧ P u ∧ MinBound.Left i k 0 m ∧
        (0 < k ∨ t u < t v)) := by
    by_cases hv : P v
    · obtain ⟨e,he,hu,rel⟩ := prev v hv
      let i := (G.slots v).idxOf e
      let k := l (G.src e) + q e - (l v + p e)
      have size := cap e
      have idx := List.idxOf_lt_length_iff.mpr he
      have get : ((G.slots v).map B)[i]? = some (arrow (len e)) := by
        simp [i,idx,List.getElem_idxOf idx,B,hu]
      have eq : N - l v = len e + k := by unfold len k; omega
      refine ⟨delay k i,normal _ _,?_,fun _ => ⟨i,G.src e,k,?_,hu,path _ _,?_⟩⟩
      · rw [show A v = arrow (N - l v) from ite_eq_left hv,eq]
        exact typed get k
      · simp [Diagram.d,i,idx,List.getElem_idxOf idx]
      · unfold k
        omega
    · refine ⟨.lam (.var 0),trivial,?_,fun bad => False.elim (hv bad)⟩
      rw [show A v = Fan.name K from ite_eq_right hv]
      exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice each
  refine ⟨m,fun v => (hm v).1,?_,?_⟩
  · apply supply ports (table dep) out inp (fun v => (hm v).2.1)
    intro e _
    by_cases hu : P (G.src e)
    · unfold B A
      rw [ite_eq_left hu,ite_eq_left hu,count,count]
      change arrow (len e + q e) = arrow (N - l (G.src e) + p e)
      have size := cap e
      congr 1
      unfold len
      omega
    · unfold B A
      rw [ite_eq_right hu,ite_eq_right hu,← Action.seq_eq,← Action.seq_eq]
      rfl
  · intro full
    obtain ⟨r,L,T,sol⟩ := (finiteOrder fin).mp full
    obtain ⟨v,hv,least⟩ := leastPair nonempty (fun u => Spine.value (T u)) t
    obtain ⟨i,u,k,get,hu,track,jump⟩ := (hm v).2.2 hv
    have get' : ((G.d v).map T)[i]? = some (T u) := by simp [get]
    have le := MinBound.balance ((sol v).2 _ rfl) get' track
    apply least u hu
    change Spine.value (T u) < Spine.value (T v) ∨
      Spine.value (T u) = Spine.value (T v) ∧ t u < t v
    omega

end Growth
end TLCA12.Offset.Cyclic
