import TLCA12.CyclicUnfold

/-! Compile a table of two-sorted port types into local System F
judgments. The test may occur inside a cycle. It goes in a third
component of the tuple, unused by the two projections. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Network Scheme Dual Rejoin

variable {V E X : Type} {D : Alphabet X} {G : Diagram V E X} {K : List Kind}
  {a b : X} {n : Nat} {v : V} {t : V → Nat}
  {A : V → Con K .star} {B C : E → Con K .star}

def Counter (D : Alphabet X) (G : Diagram V E X) :=
  ∃ m : V → Tm, (∀ u, (m u).Normal) ∧ (∀ i, Literal D i G (fun u => some (m u))) ∧
    ¬ Unbounded G.d (fun u => some (m u))

def Used (G : Diagram V E X) (e : E) := ∃ u, e ∈ G.slots u

/-- Unmentioned ports have no local use, but their equations are required. -/
theorem supply [DecidableEq X] {m : V → Tm} (ports : FiniteGraph E) (S : Table D a b K)
    (out : ∀ u, (A u).Fits 0) (inp : ∀ e, (B e).Fits 0)
    (localTyping : ∀ u, Ranked 0 ((G.slots u).map B) (m u) (A u))
    (eq : ∀ e, Used G e → S.act.run (G.take e) (B e) =
      S.act.run (G.give e) (A (G.src e))) :
    ∀ i, Literal D i G (fun u => some (m u)) := by
  classical
  obtain ⟨es,_,all⟩ := ports
  obtain ⟨L,T,ρ,lift,full⟩ := S.cover es G.take
    (fun e => S.act.run (G.give e) (A (G.src e))) (fun _ => S.act.fit _ (out _))
  have extend (e) : ∃ Z : Con L .star, Z.Fits 0 ∧ (Used G e → Z = (B e).ren ρ) ∧
      T.act.run (G.take e) Z = T.act.run (G.give e) ((A (G.src e)).ren ρ) := by
    rw [lift]
    by_cases use : Used G e
    · exact ⟨_,(inp e).ren ρ,fun _ => rfl,by rw [lift,eq e use]⟩
    obtain ⟨Z,h,hz⟩ := full e (all e)
    exact ⟨Z,h,fun f => False.elim (use f),hz⟩
  obtain ⟨Y,hy⟩ := Classical.axiomOfChoice extend
  intro i
  refine ⟨L,T.raise i,fun u => (A u).ren ρ,Y,fun u => ((out u).ren ρ).mono (Nat.zero_le _),
    fun e => (hy e).1.mono (Nat.zero_le _),?_,?_⟩
  · intro u w ew
    cases ew
    have view : (G.slots u).map Y = ((G.slots u).map B).map (Con.ren ρ) := by
      rw [List.map_map]
      exact List.map_congr_left (fun e he => (hy e).2.1 ⟨u,he⟩)
    rw [view]
    exact ((localTyping u).ren ρ).mono (Nat.zero_le _)
  · intro e
    rw [T.run_raise,T.run_raise]
    exact (hy e).2.2

structure Wiring (G : Diagram V E X) (v : V) (n : Nat) (t : V → Nat)
    (A : V → Con K .star) (B C : E → Con K .star) : Prop where
  out : ∀ u, (A u).Fits 0
  fst : ∀ e, (B e).Fits 0
  snd : ∀ e, (C e).Fits 0
  offer : ∀ u, A u = seed n K ∨ ∃ e ∈ G.slots u,
    A u = C e ∨ t (G.src e) < t u ∧ A u = B e
  clash : ∃ e ∈ G.slots v, B e = .arr (seed n K) (Fan.name K) ∨
    ∃ j ∈ G.slots v, B e = .arr (B j) (Fan.name K)

/-- Give every output a second component with the closed seed.
The two input components need only agree with it after specialization. -/
theorem Wiring.compile [DecidableEq X] (path : Wiring G v n t A B C)
    (fin : FiniteGraph V) (ports : FiniteGraph E) (S : Table D a b K)
    (first : ∀ e, Used G e → S.act.run (G.take e) (B e) =
      S.act.run (G.give e) (A (G.src e)))
    (second : ∀ e, S.act.run (G.take e) (C e) = seed n K) : Counter D G := by
  classical
  let T u := tripleTy (A u) (seed n K)
  let U e := tripleTy (B e) (C e)
  let j (u) (e) := (G.slots u).idxOf e
  let Γ u := (G.slots u).map U
  have good : (seed n K).Fits 0 := (typing n K 0).fits
  have inp (e) : (U e).Fits 0 := prodFits (path.fst e) (path.snd e)
  have slot (u) (e) (he : e ∈ G.slots u) :
      (G.d u)[j u e]? = some (G.src e) ∧ Ranked 0 (Γ u) (.var (j u e)) (U e) := by
    have h := List.idxOf_lt_length_iff.mpr he
    exact ⟨by simp [Diagram.d,j,h,List.getElem_idxOf h],
      .var (by simp [Γ,j,h,List.getElem_idxOf h]) (inp e)⟩
  have fst (u) (e) (he : e ∈ G.slots u) :
      Ranked 0 (Γ u) (left (.var (j u e))) (B e) :=
    leftType (path.fst _) (path.snd _) (slot u e he).2
  have signal (u) : ∃ x, Ranked 0 (Γ u) x (A u) ∧
      (x = badTerm n ∨ ∃ i w, (G.d u)[i]? = some w ∧
        (x = right (.var i) ∨ t w < t u ∧ x = left (.var i))) := by
    rcases path.offer u with base|⟨e,he,back|⟨lt,front⟩⟩
    · exact ⟨_,by rw [base]; exact typingIn n K 0 _,.inl rfl⟩
    · rw [back]
      exact ⟨_,rightType (path.fst _) (path.snd _) (slot u e he).2,
        .inr ⟨_,_,(slot u e he).1,.inl rfl⟩⟩
    · rw [front]
      exact ⟨_,fst _ _ he,.inr ⟨_,_,(slot u e he).1,.inr ⟨lt,rfl⟩⟩⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice signal
  obtain ⟨e,he,bad⟩ := path.clash
  have attempt : ∃ m, Ranked 0 (Γ v) m (Fan.name K) ∧
      (m = .ap (left (.var (j v e))) (badTerm n) ∨
        ∃ i w, (G.d v)[i]? = some w ∧ m = .ap (left (.var (j v e))) (left (.var i))) := by
    have op := fst v e he
    rcases bad with eq|⟨i,hi,eq⟩
    · rw [eq] at op
      exact ⟨_,.ap op (typingIn n K 0 _),.inl rfl⟩
    · rw [eq] at op
      exact ⟨_,.ap op (fst v i hi),.inr ⟨_,_,(slot v i hi).1,rfl⟩⟩
  obtain ⟨m,hm,mp⟩ := attempt
  let c (u) := if u = v then m else Tm.lam (.var 0)
  have clash : Challenge G.d n c v := by
    refine ⟨_,_,(slot v e he).1,?_⟩
    simpa only [c,ite_eq_left rfl] using mp
  have feed : Feed G.d t n f := fun u => (hf u).2
  have firstNormal (u) : (f u).Normal := by
    rcases feed u with eq|⟨i,w,_,eq|⟨_,eq⟩⟩
    · rw [eq]; exact normal n
    · simp [eq,right,Tm.Normal]
    · simp [eq,left,Tm.Normal]
  have thirdNormal (u) : (c u).Normal := by
    unfold c
    split
    · rcases mp with eq|⟨i,w,_,eq⟩ <;> simp [eq,left,Tm.Normal,normal]
    · trivial
  refine ⟨fun u => triple (f u) (badTerm n) (c u),
    fun u => tripleNormal (firstNormal u) (normal _) (thirdNormal u),
    ?_,impossible fin feed clash⟩
  apply supply (A := T) (B := U) ports S (fun u => prodFits (path.out u) good) inp
  · intro u
    apply tripleType (hf u).1 (typingIn n K 0 _)
    unfold c
    split
    · subst u
      exact hm
    · exact .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  · intro i use
    unfold U T
    rw [← S.act.seq_eq,← S.act.seq_eq,prodSub,prodSub,S.act.seq_eq,
      S.act.seq_eq,S.act.seq_eq,first i use,second i,← S.act.seq_eq]
    simp only [seed,wrap_sub]
    rfl

end TLCA12.Offset.Cyclic
