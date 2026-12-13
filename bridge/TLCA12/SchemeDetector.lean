import TLCA12.SchemeTrace

/-!
Test a projected prefix at a dependent pair. A successful or failed
test remains decided under all further letters. Products implement
conjunction, and interchanging the two outcomes gives negation.
-/
namespace TLCA12.Scheme

variable {X : Type}

structure Detector (D : Alphabet X) where
  Q : Type
  enum : List Q
  all : ∀ q, q ∈ enum
  start : Q
  move : Q → X → Q
  swap : ∀ q a b, ¬ D.dep a b → move (move q a) b = move (move q b) a
  yes : Q → Prop
  no : Q → Prop
  disjoint : ∀ q, yes q → no q → False
  keepYes : ∀ q a, yes q → yes (move q a)
  keepNo : ∀ q a, no q → no (move q a)

def Detector.run {D : Alphabet X} (M : Detector D) (u : List X) :=
  u.foldl M.move M.start

variable {D : Alphabet X}

private def tails : List X → List (List X)
  | [] => [[]]
  | x :: xs => (x :: xs) :: tails xs

private theorem tails_self_mem (r : List X) : r ∈ tails r := by
  induction r with
  | nil => simp [tails]
  | cons x r ih => simp [tails]

private theorem nil_mem_tails (r : List X) : [] ∈ tails r := by
  induction r with
  | nil => simp [tails]
  | cons x r ih => simp [tails, ih]

private theorem tail_mem_tails {r ys : List X} {y : X} (h : (y :: ys) ∈ tails r) :
    ys ∈ tails r := by
  induction r with
  | nil => simp [tails] at h
  | cons x r ih =>
    simp only [tails, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact List.mem_cons_of_mem _ (tails_self_mem _)
    · exact List.mem_cons_of_mem _ (ih h)

private theorem pair_of_tails {a b : X} {r s : List X}
    (hr : ∀ x ∈ r, x = a ∨ x = b) (hs : s ∈ tails r) :
    ∀ x ∈ s, x = a ∨ x = b := by
  induction r with
  | nil =>
    rcases s with _ | s <;> simp [tails] at hs ⊢
  | cons y r ih =>
    simp only [tails, List.mem_cons] at hs
    rcases hs with hs | hs
    · subst s
      intro x hx
      exact hr x hx
    · exact ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hs

private abbrev TraceState (r : List X) := {s : List X // s ∈ tails r} ⊕ Bool

private def traceMove [DecidableEq X] (a b : X) (r : List X) :
    TraceState r → X → TraceState r
  | .inr flag, _ => .inr flag
  | .inl ⟨[], hs⟩, x =>
      if x = a then .inr true else if x = b then .inr false else .inl ⟨[], hs⟩
  | .inl ⟨y :: ys, hs⟩, x =>
      if x = y then .inl ⟨ys, tail_mem_tails hs⟩
      else if x = a ∨ x = b then .inr false
      else .inl ⟨y :: ys, hs⟩

private theorem pair_same_or_dep {a b c d : X} (hab : D.dep a b)
    (hcd : ¬ D.dep c d) (hc : c = a ∨ c = b) (hd : d = a ∨ d = b) : c = d := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · rfl
  · exact (hcd hab).elim
  · exact (hcd (D.flip hab)).elim
  · rfl

private theorem traceMove_outside [DecidableEq X] {a b : X} {r : List X}
    (hr : ∀ x ∈ r, x = a ∨ x = b) {q : TraceState r} {x : X}
    (hxa : x ≠ a) (hxb : x ≠ b) : traceMove a b r q x = q := by
  cases q with
  | inr flag => simp [traceMove]
  | inl s =>
    cases s with
    | mk s hs =>
      cases s with
      | nil => simp [traceMove, hxa, hxb]
      | cons y ys =>
        have hy := pair_of_tails hr hs y List.mem_cons_self
        have hxy : x ≠ y := by
          intro e
          subst y
          rcases hy with h | h
          · exact hxa h
          · exact hxb h
        simp [traceMove, hxy, hxa, hxb]

private theorem traceMove_swap [DecidableEq X] {a b : X} {r : List X}
    (hab : D.dep a b) (hr : ∀ x ∈ r, x = a ∨ x = b)
    (q : TraceState r) {c d : X} (hcd : ¬ D.dep c d) :
    traceMove a b r (traceMove a b r q c) d =
      traceMove a b r (traceMove a b r q d) c := by
  by_cases hc : c = a ∨ c = b
  · by_cases hd : d = a ∨ d = b
    · have e := pair_same_or_dep hab hcd hc hd
      subst d
      rfl
    · have hda : d ≠ a := fun h => hd (Or.inl h)
      have hdb : d ≠ b := fun h => hd (Or.inr h)
      calc
        traceMove a b r (traceMove a b r q c) d = traceMove a b r q c :=
          traceMove_outside hr hda hdb
        _ = traceMove a b r (traceMove a b r q d) c := by
          rw [traceMove_outside hr hda hdb]
  · have hca : c ≠ a := fun h => hc (Or.inl h)
    have hcb : c ≠ b := fun h => hc (Or.inr h)
    calc
      traceMove a b r (traceMove a b r q c) d = traceMove a b r q d := by
        rw [traceMove_outside hr hca hcb]
      _ = traceMove a b r (traceMove a b r q d) c :=
        (traceMove_outside hr hca hcb).symm

private def traceDetector [DecidableEq X] (D : Alphabet X) (a b : X) (r : List X)
    (hab : D.dep a b) (hr : ∀ x ∈ r, x = a ∨ x = b) : Detector D where
  Q := TraceState r
  enum := (List.attach (tails r)).map (fun s => Sum.inl s) ++ [Sum.inr true, Sum.inr false]
  all := by
    intro q
    rcases q with q | q
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨q, List.mem_attach _ q, rfl⟩
    · cases q <;> simp
  start := Sum.inl ⟨r, tails_self_mem r⟩
  move := traceMove a b r
  swap := by
    intro q c d hcd
    exact traceMove_swap hab hr q hcd
  yes := fun q => q = Sum.inr true
  no := fun q => q = Sum.inr false
  disjoint := by
    intro q hyes hno
    subst q
    cases hno
  keepYes := by
    intro q x hq
    subst q
    simp [traceMove]
  keepNo := by
    intro q x hq
    subst q
    simp [traceMove]

private theorem trace_fold_suffix [DecidableEq X] {a b : X} {R s : List X}
    (hs : s ∈ tails R) :
    s.foldl (traceMove a b R) (Sum.inl ⟨s, hs⟩) =
      Sum.inl ⟨[], nil_mem_tails R⟩ := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.foldl_cons]
    simp only [traceMove]
    exact ih (tail_mem_tails hs)

private theorem split_not_comparable {p q : List X} (h : ¬ Comparable p q) :
    ∃ r a b p' q', a ≠ b ∧ p = r ++ a :: p' ∧ q = r ++ b :: q' := by
  induction p generalizing q with
  | nil => exact (h (Or.inl List.nil_prefix)).elim
  | cons x p ih =>
    cases q with
    | nil => exact (h (Or.inr List.nil_prefix)).elim
    | cons y q =>
      by_cases e : x = y
      · subst y
        have h' : ¬ Comparable p q := by
          intro hc
          apply h
          rcases hc with hpq | hqp
          · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hpq⟩)
          · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hqp⟩)
        obtain ⟨r,a,b,p',q',hne,hp,hq⟩ := ih h'
        refine ⟨x :: r, a, b, p', q', hne, ?_, ?_⟩
        · simpa [List.cons_append] using congrArg (List.cons x) hp
        · simpa [List.cons_append] using congrArg (List.cons x) hq
      · exact ⟨[], x, y, p, q, e, rfl, rfl⟩

private theorem pair_membership_swap {a b c d x : X}
    (hc : c = a ∨ c = b) (hd : d = a ∨ d = b) (hne : c ≠ d) :
    (x = a ∨ x = b) ↔ (x = c ∨ x = d) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all [or_comm]

private theorem watch_swap [DecidableEq X] {a b c d : X}
    (hc : c = a ∨ c = b) (hd : d = a ∨ d = b) (hne : c ≠ d)
    (z : List X) : watch c d z = watch a b z := by
  unfold watch
  have hp : (fun x => decide (x = c ∨ x = d)) =
      (fun x => decide (x = a ∨ x = b)) := by
    funext x
    by_cases hcd : x = c ∨ x = d
    · have hab := (pair_membership_swap hc hd hne).mpr hcd
      simp [hcd, hab]
    · have hab : ¬(x = a ∨ x = b) := fun h =>
        hcd ((pair_membership_swap hc hd hne).mp h)
      simp [hcd, hab]
  rw [hp]

theorem together {Q R : Type} (qs : List Q) (rs : List R)
    (hq : ∀ q, q ∈ qs) (hr : ∀ s, s ∈ rs) :
    ∀ z : Q × R, z ∈ qs.flatMap (fun q => rs.map (fun s => (q,s))) := by
  rintro ⟨q,s⟩
  exact List.mem_flatMap.mpr ⟨q,hq _,List.mem_map.mpr ⟨s,hr _,rfl⟩⟩

theorem runPair {Q R : Type} (f : Q → X → Q) (g : R → X → R)
    (u : List X) (q : Q) (s : R) :
    u.foldl (fun z x => (f z.1 x,g z.2 x)) (q,s) = (u.foldl f q,u.foldl g s) := by
  induction u generalizing q s with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

def Detector.both (M N : Detector D) : Detector D where
  Q := M.Q × N.Q
  enum := M.enum.flatMap fun q => N.enum.map fun s => (q,s)
  all := together _ _ M.all N.all
  start := (M.start,N.start)
  move z x := (M.move z.1 x,N.move z.2 x)
  swap _ _ _ e := Prod.ext (M.swap _ _ _ e) (N.swap _ _ _ e)
  yes z := M.yes z.1 ∧ N.yes z.2
  no z := M.no z.1 ∨ N.no z.2
  disjoint _ h f := f.elim (M.disjoint _ h.1) (N.disjoint _ h.2)
  keepYes _ a h := ⟨M.keepYes _ a h.1,N.keepYes _ a h.2⟩
  keepNo _ a h := h.imp (M.keepNo _ a) (N.keepNo _ a)

theorem Detector.bothRun (M N : Detector D) (u : List X) :
    (M.both N).run u = (M.run u,N.run u) := runPair M.move N.move u M.start N.start

def Detector.neg (M : Detector D) : Detector D where
  Q := M.Q
  enum := M.enum
  all := M.all
  start := M.start
  move := M.move
  swap := M.swap
  yes := M.no
  no := M.yes
  disjoint _ h f := M.disjoint _ f h
  keepYes := M.keepNo
  keepNo := M.keepYes

def alwaysYes (D : Alphabet X) : Detector D where
  Q := Unit
  enum := [()]
  all _ := by simp
  start := ()
  move _ _ := ()
  swap _ _ _ _ := rfl
  yes _ := True
  no _ := False
  disjoint _ _ h := h
  keepYes _ _ _ := trivial
  keepNo _ _ h := h

private theorem trace_fold_filter [DecidableEq X] {a b : X} {r : List X}
    (hr : ∀ x ∈ r, x = a ∨ x = b) (q : TraceState r) (z : List X) :
    z.foldl (traceMove a b r) q = (watch a b z).foldl (traceMove a b r) q := by
  induction z generalizing q with
  | nil => rfl
  | cons x z ih =>
    by_cases hx : x = a ∨ x = b
    · simpa [watch, hx] using ih (traceMove a b r q x)
    · have hxa : x ≠ a := fun h => hx (Or.inl h)
      have hxb : x ≠ b := fun h => hx (Or.inr h)
      simpa [watch, hx, traceMove_outside hr hxa hxb] using ih q

private theorem trace_fold_absorb [DecidableEq X] {a b : X} {r : List X}
    (flag : Bool) (z : List X) :
    z.foldl (traceMove a b r) (Sum.inr flag) = Sum.inr flag := by
  induction z with
  | nil => rfl
  | cons x z ih =>
    simp only [List.foldl_cons, traceMove]
    exact ih

private theorem oneDetector [DecidableEq X] {D : Alphabet X} {u v : List X}
    (h : ¬ Compatible D u v) :
    ∃ M : Detector D, M.yes (M.run v) ∧ M.no (M.run u) := by
  unfold Compatible at h
  obtain ⟨a, ha⟩ := Classical.not_forall.mp h
  obtain ⟨b, hb⟩ := Classical.not_forall.mp ha
  obtain ⟨hab, hn⟩ := Classical.not_imp.mp hb
  obtain ⟨r, c, d, p, q, hne, hu, hv⟩ := split_not_comparable hn
  have hcp : c = a ∨ c = b := by
    simpa only [decide_eq_true_eq] using
      (List.mem_filter.mp
        (show c ∈ watch a b u by rw [hu]; exact List.mem_append_right _ List.mem_cons_self)).2
  have hdp : d = a ∨ d = b := by
    simpa only [decide_eq_true_eq] using
      (List.mem_filter.mp
        (show d ∈ watch a b v by rw [hv]; exact List.mem_append_right _ List.mem_cons_self)).2
  have hr : ∀ x ∈ r, x = d ∨ x = c := by
    intro x hx
    have hx' : x = a ∨ x = b := by
      simpa only [decide_eq_true_eq] using
        (List.mem_filter.mp
          (show x ∈ watch a b u by rw [hu]; exact List.mem_append_left _ hx)).2
    simpa [or_comm] using (pair_membership_swap hcp hdp hne).mp hx'
  have hab' : D.dep d c := by
    rcases hcp with rfl | rfl <;> rcases hdp with rfl | rfl
    · exact (hne rfl).elim
    · exact D.flip hab
    · exact hab
    · exact (hne rfl).elim
  have hwatch_u : watch d c u = r ++ c :: p := by
    exact (watch_swap hdp hcp (Ne.symm hne) u).trans hu
  have hwatch_v : watch d c v = r ++ d :: q := by
    exact (watch_swap hdp hcp (Ne.symm hne) v).trans hv
  let M := traceDetector D d c r hab' hr
  refine ⟨M, ?_, ?_⟩
  · dsimp [M, Detector.run]
    change v.foldl (traceMove d c r) (Sum.inl ⟨r, tails_self_mem r⟩) = Sum.inr true
    rw [trace_fold_filter hr, hwatch_v, List.foldl_append]
    rw [trace_fold_suffix (tails_self_mem r)]
    rw [List.foldl_cons]
    simp [traceMove]
    exact trace_fold_absorb true q
  · dsimp [M, Detector.run]
    change u.foldl (traceMove d c r) (Sum.inl ⟨r, tails_self_mem r⟩) = Sum.inr false
    rw [trace_fold_filter hr, hwatch_u, List.foldl_append]
    rw [trace_fold_suffix (tails_self_mem r)]
    rw [List.foldl_cons]
    simp [traceMove, hne]
    exact trace_fold_absorb false p

theorem detector [DecidableEq X] {D : Alphabet X} {us : List (List X)} {v : List X}
    (h : ∀ u ∈ us, ¬ Compatible D u v) :
    ∃ M : Detector D, M.yes (M.run v) ∧ ∀ u ∈ us, M.no (M.run u) := by
  classical
  induction us with
  | nil =>
    refine ⟨alwaysYes D, trivial, ?_⟩
    simp
  | cons u us ih =>
    obtain ⟨A,a,f⟩ := oneDetector (h u List.mem_cons_self)
    obtain ⟨B,b,g⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine ⟨A.both B,?_,?_⟩
    · rw [Detector.bothRun]
      exact ⟨a,b⟩
    · intro w hw
      rw [Detector.bothRun]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl f
      · exact Or.inr (g w hw)

end TLCA12.Scheme
