import TLCA12.DualFork

/-! A conflict between the giving word and its supplier requires
only one port. At the first wrong letter replace the residual name
by the closed arrow from the seed to the identity type. -/
namespace TLCA12.Offset.Dual.Single
open FomegaCollapse Scheme Network Rejoin

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {a b : X} {ws : List (List X)} {w : List X}

def keys (ws : List (List X)) := ws.flatMap Fork.suffixes
abbrev ctx (ws : List (List X)) := Scheme.slots (keys ws)
def wrong (K : List Kind) := Con.arr (seed 0 K) (Fan.name K)

noncomputable def code (ws : List (List X)) (w : List X) : Con (ctx ws) .star :=
  if w = [] then seed 0 _
  else if h : w ∈ keys ws then .var (rowName (ctx ws) (keys ws) w h).choose
  else seed 0 _

theorem fits (ws : List (List X)) (w : List X) : (code ws w).Fits 0 := by
  have ok : (seed 0 (ctx ws)).Fits 0 := ⟨Fan.good _ _,Fan.good _ _⟩
  unfold code
  split
  · exact ok
  split
  · exact Nat.zero_le _
  · exact ok

theorem empty (ws : List (List X)) : code ws [] = seed 0 _ := by simp [code]

private noncomputable def output (ws : List (List X)) (c : X) (w : List X) :=
  if w.head? = some c then code ws w.tail else wrong (ctx ws)

private theorem outFit (ws : List (List X)) (c : X) (w : List X) :
    (output ws c w).Fits 0 := by
  unfold output
  split
  · exact fits _ _
  · exact ⟨⟨Fan.good _ _,Fan.good _ _⟩,Fan.good _ _⟩

noncomputable def table (ws : List (List X)) (dep : D.dep a b) :
    Table D a b (ctx ws) where
  dep := dep
  base := Table.ground _
  act := {
    op := fun c => if c = a ∨ c = b then row (output ws c) (keys ws) else KSub.identity
    fits := by
      intro c
      split
      · exact rowFits _ (outFit ws c) _
      · exact fun ⦃_⦄ _ h => h
    swap := by
      intro c d nd P
      split <;> split
      · rename_i k h
        exfalso
        apply nd
        rcases h with rfl|rfl <;> rcases k with e|e <;> subst d
        · exact D.same _
        · exact dep
        · exact D.flip dep
        · exact D.same _
      all_goals simp only [Con.sub_id]; exact .refl _ }
  idle := fun _ h => ite_eq_right h

private theorem step {c d : X} (dep : D.dep a b) (active : c = a ∨ c = b)
    (has : Fork.Known ws (d::w)) :
    (code ws (d::w)).sub ((table ws dep).act.op c) =
      if d = c then code ws w else wrong (ctx ws) := by
  have mem : d::w ∈ keys ws := by
    obtain ⟨p,hp,e⟩ := has
    exact List.mem_flatMap.mpr ⟨p,hp,Fork.suffix_mem e⟩
  have eq : (table ws dep).act.op c = row (output ws c) (keys ws) := ite_eq_left active
  rw [eq,code,ite_eq_right (List.cons_ne_nil _ _),dite_eq_left mem,Con.sub,
    (rowName (ctx ws) (keys ws) (d::w) mem).choose_spec]
  simp [output]

private theorem front (a b c : X) (u : List X) : watch a b (c::u) =
    if c = a ∨ c = b then c::watch a b u else watch a b u := by
  simp [watch,List.filter_cons]

theorem peel (dep : D.dep a b) (u : List X) (h : Fork.Known ws (watch a b u ++ w)) :
    (table ws dep).act.run u (code ws (watch a b u ++ w)) = code ws w := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [Action.run]
    rw [front] at h ⊢
    by_cases active : c = a ∨ c = b
    · rw [ite_eq_left active,List.cons_append] at h ⊢
      rw [step dep active h,ite_eq_left rfl]
      exact ih h.tail
    · rw [ite_eq_right active] at h ⊢
      rw [(table ws dep).idle c active,Con.sub_id]
      exact ih h

theorem mismatch (dep : D.dep a b) (u : List X) (h : Fork.Known ws w)
    (bad : ¬ Comparable (watch a b u) w) :
    (table ws dep).act.run u (code ws w) = wrong (ctx ws) := by
  induction u generalizing w with
  | nil => exact False.elim (bad (.inl List.nil_prefix))
  | cons c u ih =>
    rw [Action.run]
    rw [front] at bad
    by_cases active : c = a ∨ c = b
    · rw [ite_eq_left active] at bad
      cases w with
      | nil => exact False.elim (bad (.inr List.nil_prefix))
      | cons d w =>
        rw [step dep active h]
        by_cases eq : d = c
        · subst d
          rw [ite_eq_left rfl]
          exact ih h.tail (by simpa only [Comparable,List.cons_prefix_cons,true_and] using bad)
        · rw [ite_eq_right eq,← Action.seq_eq]
          rfl
    · rw [ite_eq_right active] at bad
      rw [(table ws dep).idle c active,Con.sub_id]
      exact ih h bad

theorem failure {G : Diagram V E X} {v : V} {s : V → List X} {e : E}
    (fin : FiniteGraph V) (ports : FiniteGraph E) (ac : Acyclic G.d)
    (dep : D.dep a b) (supply : ∀ u, Supply a b G s u)
    (he : e ∈ G.slots v) (bad : ¬ Matches a b G s e) : Failure D G := by
  classical
  obtain ⟨es,_,all⟩ := ports
  let ws := words a b G s es
  let A (u : V) := code ws (s u)
  let B (i : E) := if Matches a b G s i then code ws (block a b G s i)
    else wrong (ctx ws)
  have path : Route G v 0 (fun _ => True) A B := by
    refine ⟨fun _ => fits _ _,?_,?_,⟨e,he,trivial,.inl (ite_eq_right bad)⟩⟩
    · intro i
      unfold B
      split
      · exact fits _ _
      · exact ⟨⟨Fan.good _ _,Fan.good _ _⟩,Fan.good _ _⟩
    · intro u
      rcases supply u with hz|⟨i,hi,ok,eq⟩
      · exact .inl (by unfold A; rw [hz,empty])
      · exact .inr ⟨i,hi,trivial,by unfold A B; rw [eq,ite_eq_left ok]⟩
  apply path.compile fin ac (table ws dep)
  intro i
  by_cases h : Matches a b G s i
  · unfold B
    rw [ite_eq_left h]
    exact balance all (table ws dep) (code ws) (empty ws) (fun u _ => peel dep u) i h
  · have known : Fork.Known ws (s (G.src i)) := (listed all i).2
    unfold B A
    rw [ite_eq_right h,mismatch dep _ known h,← Action.seq_eq]
    rfl

end TLCA12.Offset.Dual.Single
