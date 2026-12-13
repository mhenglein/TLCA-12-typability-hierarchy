import TLCA12.Offset

/-! On a circuit the two accumulated words run in opposite orders.
Only swaps between opposite sides will be used. -/
namespace TLCA12.Offset
open FomegaCollapse Scheme Network

variable {V E X : Type} {r : Nat} {K : List Kind} {D : Alphabet X}
  {G : Diagram V E X} {S : Action D r K} {A B C : Con K .star} {b : Tm}

def Route (G : Diagram V E X) (S : Action D r K) (A : Con K .star)
    (b : Tm) (B : Con K .star) :=
  ∃ u v, Product G.give u ∧ Product G.take v ∧ Ranked r [S.run u A] b (S.run v B)

/-- A single slot supplies the first segment, even with polymorphic
instantiation steps between the declaration and the client. -/
theorem start {e : E} (u : Ranked r [S.run (G.give e) A] (.var 0) (S.run (G.take e) B))
    (t : Ranked r [B] b C) : Route G S A b C :=
  ⟨_,_,.one e,.one e,changeInput u (act t S _)⟩

theorem relay (cross : Cross D G) (hb : B.Fits r) (h : Route G S A b B)
    (f : Route G S B (.var 0) C) : Route G S A b C := by
  obtain ⟨u,v,hu,hv,t⟩ := h
  obtain ⟨w,z,hw,hz,g⟩ := f
  refine ⟨_,_,.cat hu hw,.cat hz hv,?_⟩
  have body := act t S w
  have pass := act g S v
  rw [← S.apply_append,← S.apply_append] at body pass
  have eq := S.congr (Product.swap cross hw hv).flip B
  exact Circuit.transport pass (body.conv eq (S.fit _ hb))

theorem runs (cross : Cross D G) (ha : A.Fits r)
    (h : Route G S A b A) : Runs r (.lam b) := by
  obtain ⟨u,v,hu,hv,t⟩ := h
  apply commutingRuns ha (S.bound u) (S.bound v) ((Product.swap cross hu hv).comm S)
  rw [S.seq_eq,S.seq_eq]
  exact .lam t (S.fit u ha)

variable [DecidableEq V] (c : Circuit G.d) [DecidablePred c.live]

/-- Select the actual slot used by the compiler, including duplicates. -/
private theorem chosen {T : V → Con K .star} {U : E → Con K .star}
    (h : Realizes G (fun v => some (c.label b v)) S T U)
    (v : V) (hv : c.live v) :
    Route G S (T (c.parent v)) (if v = c.root then b else .var 0) (T v) := by
  let f := slots [c.parent v] (G.d v)
  have eq (i) : ((G.slots v)[f i]?).map G.src = [c.parent v][i]? := by
    rw [← List.getElem?_map]
    change (G.d v)[f i]? = _
    cases i with
    | zero =>
      have hv' := (c.link v hv).1
      simp [f,slots,List.idxOf_lt_length_iff.mpr hv',List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv')]
    | succ i => simp [f,slots]
  have base : ((G.slots v)[f 0]?).map G.src = some (c.parent v) := eq 0
  obtain ⟨e,he,es⟩ := Option.map_eq_some_iff.mp base
  have use := h.edge e
  rw [es] at use
  have g := h.term v _ rfl
  rw [Circuit.label,ite_eq_left hv] at g
  apply start use
  apply Ranked.unrename f g
  intro i Y hy
  cases i with
  | zero => simpa [he] using hy
  | succ i =>
    have none : (G.slots v)[f (i+1)]? = none := by simpa using eq (i+1)
    simp [none] at hy

theorem backwards (cross : Cross D G) (h : At D r G (fun v => some (c.label b v))) :
    Runs r (.lam b) := by
  obtain ⟨K,S,T,U,h⟩ := h
  let P (v) := Route G S (T (c.parent c.root)) b (T v)
  have base : P c.root := by simpa [P] using chosen c h _ c.start
  have step (v) (hv : c.live v) (ne : v ≠ c.root) (ih : P (c.parent v)) : P v := by
    have f := chosen c h v hv
    rw [ite_eq_right ne] at f
    exact relay cross (h.out _) ih f
  exact runs cross (h.out _) (c.propagate P base step _ (c.link _ c.start).2)

omit [DecidableEq V] in
theorem hierarchy (cross : Cross D G) (cyc : ¬ Acyclic G.d) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, At D i G (fun v => some (t v)) ↔ j < i := by
  classical
  obtain ⟨c⟩ := circuit cyc
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  have hn := Tm.witness_normal j
  rw [hb] at hn
  refine ⟨c.label b,c.normal hn,fun i => ⟨fun h => ?_,fun e => ?_⟩⟩
  · have run := backwards c cross h
    rw [← hb] at run
    exact (Scheme.hierarchy i j).2.2.mp run
  · apply free
    apply c.forward
    rw [← hb]
    exact (witness_exact_order j i).mpr e

end TLCA12.Offset
