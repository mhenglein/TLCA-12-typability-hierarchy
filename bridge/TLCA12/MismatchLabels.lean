import TLCA12.Offset
import TLCA12.SchemeDetector

/-!
Generic finite-state interpolation for two incompatible words.

The public interpolation theorem in `SchemeLabels` is stated for proper
types.  The present file repeats its finite-state realization at an
arbitrary constructor kind.  This is needed when a giving and taking word
are tested at a constructor kind different from `★`.
-/
namespace TLCA12.Offset.Mismatch

open FomegaCollapse
open TLCA12.Scheme

variable {X : Type} {Q : Type} {V W : List Kind} {r : Nat} {j : Kind}
  {D : Alphabet X}

def slotsAt (j : Kind) (qs : List Q) : List Kind := qs.map fun _ => j

def rowAt (j : Kind) (f : Q → Con V j) : (qs : List Q) → KSub (slotsAt j qs) V
  | [], _, x => nomatch x
  | q :: _, _, .top => f q
  | _ :: qs, _, .old y => rowAt j f qs y

theorem rowAtFits (f : Q → Con V j) (ok : ∀ q, (f q).Fits r) (qs : List Q) :
    KSub.Fits r (rowAt j f qs) := by
  induction qs with
  | nil => intro _ x; cases x
  | cons q qs ih =>
    intro i x h
    cases x with
    | top => exact ok q
    | old y => exact ih y h

theorem rowAtName (V : List Kind) (qs : List Q) (q : Q) (has : q ∈ qs) :
    ∃ x : KVar (slotsAt j qs) j, ∀ f : Q → Con V j, rowAt j f qs x = f q := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    rcases List.mem_cons.mp has with rfl | e
    · exact ⟨.top, fun _ => rfl⟩
    · obtain ⟨y, h⟩ := ih e
      exact ⟨.old y, h⟩

theorem rowAtMatch (f g : Q → Con V j) (s u : KSub V W)
    (h : ∀ q, (f q).sub s = (g q).sub u) (qs : List Q) :
    ∀ ⦃k⦄ (x : KVar (slotsAt j qs) k),
      (rowAt j f qs x).sub s = (rowAt j g qs x).sub u := by
  induction qs with
  | nil => intro k x; cases x
  | cons q qs ih =>
    intro k x
    cases x with
    | top => exact h q
    | old y => exact ih y

theorem rowAtCommute {qs : List Q} (f g : Q → Con (slotsAt j qs) j)
    (h : ∀ q, (f q).sub (rowAt j g qs) = (g q).sub (rowAt j f qs)) :
    Commute (rowAt j f qs) (rowAt j g qs) := by
  intro A
  rw [Con.sub_sub, Con.sub_sub]
  have e : (fun ⦃k⦄ (x : KVar (slotsAt j qs) k) =>
      (rowAt j f qs x).sub (rowAt j g qs)) =
      (fun ⦃k⦄ (x : KVar (slotsAt j qs) k) =>
      (rowAt j g qs x).sub (rowAt j f qs)) := by
    funext k x
    exact rowAtMatch f g _ _ h qs x
  rw [e]
  exact .refl _

theorem closedFixedAt (A : Con [] j) (s : KSub V V) :
    (A.ren (fromEmpty V)).sub s = A.ren (fromEmpty V) := by
  rw [Con.ren_sub, Con.ren_eq_sub]
  congr 1
  funext k x
  cases x

def runAt (S : Action D r V) (u : List X) (A : Con V j) : Con V j :=
  match u with
  | [] => A
  | x :: xs => runAt S xs (A.sub (S.op x))

theorem runAt_seq (S : Action D r V) (u : List X) (A : Con V j) :
    runAt S u A = A.sub (S.seq u) := by
  induction u generalizing A with
  | nil => exact A.sub_id.symm
  | cons x u ih =>
    rw [runAt, ih, Action.seq]
    rw [Con.sub_sub]

structure MachineAt (D : Alphabet X) (r : Nat) (j : Kind) where
  Q : Type
  enum : List Q
  all : ∀ q, q ∈ enum
  start : Q
  move : Q → X → Q
  swap : ∀ q a b, ¬ D.dep a b → move (move q a) b = move (move q b) a
  label : Q → Option (Con [] j)
  fits : ∀ q A, label q = some A → A.Fits r
  keep : ∀ q a A, label q = some A → label (move q a) = some A

def MachineAt.read (M : MachineAt D r j) (u : List X) :=
  M.label (u.foldl M.move M.start)

theorem MachineAt.realize (M : MachineAt D r j) (hj : j.order ≤ r) :
    ∃ (V : List Kind) (S : Action D r V) (P : Con V j), P.Fits r ∧
      ∀ u A, M.read u = some A → runAt S u P = A.ren (fromEmpty V) := by
  let V := slotsAt j M.enum
  let name (q : M.Q) := Classical.choose (rowAtName (j := j) V M.enum q (M.all q))
  have hn (q : M.Q) : ∀ f : M.Q → Con V j,
      rowAt j f M.enum (name q) = f q :=
    Classical.choose_spec (rowAtName (j := j) V M.enum q (M.all q))
  let paint (q : M.Q) : Con V j :=
    match M.label q with
    | none => .var (name q)
    | some A => A.ren (fromEmpty V)
  have fit (q : M.Q) : (paint q).Fits r := by
    unfold paint
    cases e : M.label q with
    | none => exact hj
    | some A =>
      simpa only [paint, e] using (M.fits _ _ e).ren _
  let act (a : X) := rowAt j (fun q => paint (M.move q a)) M.enum
  have step (q : M.Q) (a : X) :
      (paint q).sub (act a) = paint (M.move q a) := by
    cases e : M.label q with
    | none =>
      change (match M.label q with
        | none => Con.var (name q)
        | some A => A.ren (fromEmpty V)).sub (act a) = _
      rw [e]
      exact hn q (fun y => paint (M.move y a))
    | some A =>
      simp only [paint, e, M.keep q a A e]
      exact closedFixedAt A (act a)
  have eq (a b : X) (e : ¬ D.dep a b) : Commute (act a) (act b) := by
    apply rowAtCommute
    intro q
    exact (step _ b).trans ((congrArg paint (M.swap q a b e)).trans (step _ a).symm)
  let S : Action D r V :=
    ⟨act, fun a => rowAtFits _ (fun q => fit (M.move q a)) _, eq⟩
  have path (w : List X) (q : M.Q) :
      runAt S w (paint q) = paint (w.foldl M.move q) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      change runAt S w ((paint q).sub (act a)) = _
      rw [step, ih]
      rfl
  refine ⟨V, S, paint M.start, fit _, ?_⟩
  intro u A h
  unfold MachineAt.read at h
  rw [path]
  simp only [paint, h]

theorem realizeTwo [DecidableEq X] {a b : List X}
    (inc : ¬ Compatible D a b) {j : Kind} {r : Nat}
    (hj : j.order ≤ r) {L R : Con [] j} (fl : L.Fits r) (fr : R.Fits r) :
    ∃ (V : List Kind) (S : Action D r V) (U : Con V j), U.Fits r ∧
      U.sub (S.seq a) = L.ren (fromEmpty V) ∧
      U.sub (S.seq b) = R.ren (fromEmpty V) := by
  classical
  obtain ⟨M, hy, hn⟩ :=
    detector (D := D) (us := [a]) (v := b)
      (by intro u hu; rcases List.mem_singleton.mp hu with rfl; exact inc)
  let label (q : M.Q) : Option (Con [] j) :=
    if M.yes q then some R else if M.no q then some L else none
  have yes {q : M.Q} (h : M.yes q) : label q = some R := by
    simp [label, h]
  have no {q : M.Q} (h : M.no q) : label q = some L := by
    simp only [label, ite_eq_right (fun e => M.disjoint q e h), ite_eq_left h]
  have valid (q : M.Q) (T : Con [] j) (h : label q = some T) : T.Fits r := by
    unfold label at h
    split at h
    · cases h; exact fr
    · split at h
      · cases h; exact fl
      · contradiction
  have keep (q : M.Q) (x : X) (T : Con [] j) (h : label q = some T) :
      label (M.move q x) = some T := by
    unfold label at h ⊢
    split at h
    next e => cases h; exact ite_eq_left (M.keepYes _ _ e)
    next =>
      split at h
      next e =>
        have n := M.keepNo q x e
        rw [ite_eq_right (fun f => M.disjoint _ f n), ite_eq_left n]
        exact h
      next => contradiction
  let F : MachineAt D r j :=
    ⟨M.Q, M.enum, M.all, M.start, M.move, M.swap, label, valid, keep⟩
  obtain ⟨V, S, U, pu, read⟩ := F.realize hj
  have rb : F.read b = some R := by
    unfold MachineAt.read
    exact yes hy
  have ra : F.read a = some L := by
    unfold MachineAt.read
    exact no (hn a List.mem_cons_self)
  refine ⟨V, S, U, pu, ?_, ?_⟩
  · rw [← runAt_seq]
    exact read a L ra
  · rw [← runAt_seq]
    exact read b R rb

end TLCA12.Offset.Mismatch
