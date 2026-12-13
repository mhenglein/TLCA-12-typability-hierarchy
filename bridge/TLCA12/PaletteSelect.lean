import TLCA12.MismatchLabels

/-! At any fixed kind within the order bound, pairwise incompatible
words can select arbitrary closed constructors, with literal equality.
The detectors and their product are those of SchemeLabels. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Mismatch

variable {X C : Type} {D : Alphabet X} {r : Nat} {j : Kind} {u : List X}

noncomputable def attachAt (M : Detector D) (F : MachineAt D r j)
    (A : Con [] j) (a : A.Fits r) : MachineAt D r j := by
  classical
  let label (z : M.Q × F.Q) : Option (Con [] j) :=
    if M.yes z.1 then some A else if M.no z.1 then F.label z.2 else none
  refine ⟨M.Q × F.Q, _, Scheme.together _ _ M.all F.all, (M.start,F.start),
    (fun z x => (M.move z.1 x,F.move z.2 x)),
    (fun z x y e => Prod.ext (M.swap _ _ _ e) (F.swap _ _ _ e)),
    label, ?_, ?_⟩
  · intro z B h
    unfold label at h
    split at h
    · cases h; exact a
    · split at h
      · exact F.fits _ _ h
      · contradiction
  · intro z x B h
    unfold label at h ⊢
    split at h
    next e =>
      cases h
      exact ite_eq_left (M.keepYes _ x e)
    next =>
      split at h
      next e =>
        have n := M.keepNo _ x e
        rw [ite_eq_right (fun f => M.disjoint _ f n), ite_eq_left n]
        exact F.keep _ _ _ h
      next => contradiction

theorem pickedAt (M : Detector D) (F : MachineAt D r j)
    (A : Con [] j) (a : A.Fits r) (h : M.yes (M.run u)) :
    (attachAt M F A a).read u = some A := by
  simp only [MachineAt.read, attachAt, runPair]
  exact ite_eq_left h

theorem skippedAt (M : Detector D) (F : MachineAt D r j)
    (A : Con [] j) (a : A.Fits r) (h : M.no (M.run u)) :
    (attachAt M F A a).read u = F.read u := by
  simp only [MachineAt.read, attachAt, runPair]
  unfold Detector.run at h
  rw [ite_eq_right (fun e => M.disjoint _ e h), ite_eq_left h]

def voidMachineAt (D : Alphabet X) (r : Nat) (j : Kind) : MachineAt D r j where
  Q := Unit
  enum := [()]
  all _ := by simp
  start := ()
  move _ _ := ()
  swap _ _ _ _ := rfl
  label _ := none
  fits _ _ h := by contradiction
  keep _ _ _ h := by contradiction

theorem labelMachineAt [DecidableEq X]
    (cs : List C) (nodup : cs.Nodup)
    (code : C → List X) (target : C → Con [] j)
    (incompatible : ∀ ⦃c d⦄, c ∈ cs → d ∈ cs → c ≠ d →
      ¬ Compatible D (code d) (code c))
    (fit : ∀ c, c ∈ cs → (target c).Fits r) :
    ∃ F : MachineAt D r j, ∀ c, c ∈ cs → F.read (code c) = some (target c) := by
  induction cs with
  | nil =>
    exact ⟨voidMachineAt D r j, by simp⟩
  | cons c cs ih =>
    have hc : c ∉ cs := (List.nodup_cons.mp nodup).1
    have nd : cs.Nodup := (List.nodup_cons.mp nodup).2
    obtain ⟨M, yes, no⟩ := detector (D := D) (us := cs.map code) (v := code c) (by
      intro u hu
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
      apply incompatible (List.mem_cons_self) (List.mem_cons_of_mem _ hd)
      intro e
      exact hc (e ▸ hd))
    obtain ⟨F, out⟩ := ih nd
      (fun {d e} hd he hne => incompatible (List.mem_cons_of_mem _ hd)
        (List.mem_cons_of_mem _ he) hne)
      (fun d hd => fit d (List.mem_cons_of_mem _ hd))
    refine ⟨attachAt M F (target c) (fit c List.mem_cons_self), ?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with e | hd
    · subst d
      exact pickedAt M F (target c) (fit c List.mem_cons_self) yes
    · rw [skippedAt M F (target c) (fit c List.mem_cons_self) (no _
        (List.mem_map.mpr ⟨d, hd, rfl⟩))]
      exact out d hd

theorem interpolateAt [DecidableEq X]
    (cs : List C) (nodup : cs.Nodup)
    (code : C → List X) (target : C → Con [] j)
    (incompatible : ∀ ⦃c d⦄, c ∈ cs → d ∈ cs → c ≠ d →
      ¬ Compatible D (code d) (code c))
    (fit : ∀ c, c ∈ cs → (target c).Fits r)
    (hj : j.order ≤ r) :
    ∃ (V : List Kind) (S : Action D r V) (P : Con V j), P.Fits r ∧
      ∀ c, c ∈ cs → P.sub (S.seq (code c)) = Con.ren (fromEmpty V) (target c) := by
  obtain ⟨M, out⟩ := labelMachineAt cs nodup code target incompatible fit
  obtain ⟨V, S, P, p, read⟩ := M.realize hj
  refine ⟨V, S, P, p, ?_⟩
  intro c hc
  rw [← runAt_seq]
  exact read (code c) (target c) (out c hc)

end TLCA12.Offset.Palette
