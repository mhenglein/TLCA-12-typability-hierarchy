import TLCA12.SchemeWords

/-!
Encode a finite set of states by free ground names. A row of the
transition table sends each name to an arbitrary prescribed type.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {Q : Type} {V W : List Kind} {r : Nat}

def slots (qs : List Q) : List Kind := qs.map fun _ => .star

def row (f : Q → Con V .star) : (qs : List Q) → KSub (slots qs) V
  | [], _, x => nomatch x
  | q :: _, _, .top => f q
  | _ :: qs, _, .old y => row f qs y

theorem rowFits (f : Q → Con V .star) (ok : ∀ q, (f q).Fits r) (qs : List Q) :
    KSub.Fits r (row f qs) := by
  induction qs with
  | nil => intro _ x; cases x
  | cons q qs ih =>
    intro i x h
    cases x with
    | top => exact ok q
    | old y => exact ih y h

theorem rowName (V : List Kind) (qs : List Q) (q : Q) (has : q ∈ qs) :
    ∃ x : KVar (slots qs) .star, ∀ f : Q → Con V .star, row f qs x = f q := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    rcases List.mem_cons.mp has with rfl | e
    · exact ⟨.top,fun _ => rfl⟩
    · obtain ⟨y,h⟩ := ih e
      exact ⟨.old y,h⟩

theorem rowMatch (f g : Q → Con V .star) (s u : KSub V W)
    (h : ∀ q, (f q).sub s = (g q).sub u) (qs : List Q) :
    ∀ ⦃j⦄ (x : KVar (slots qs) j), (row f qs x).sub s = (row g qs x).sub u := by
  induction qs with
  | nil => intro _ x; cases x
  | cons q qs ih =>
    intro j x
    cases x with
    | top => exact h q
    | old y => exact ih y

theorem rowCommute {qs : List Q} {f g : Q → Con (slots qs) .star}
    (h : ∀ q, (f q).sub (row g qs) = (g q).sub (row f qs)) :
    Commute (row f qs) (row g qs) := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  have e : (fun ⦃j⦄ (x : KVar (slots qs) j) => (row f qs x).sub (row g qs)) =
      (fun ⦃j⦄ (x : KVar (slots qs) j) => (row g qs x).sub (row f qs)) := by
    funext j x
    exact rowMatch f g _ _ h qs x
  rw [e]
  exact .refl _

theorem closedFixed (A : Con [] .star) (s : KSub V V) :
    (A.ren (fromEmpty V)).sub s = A.ren (fromEmpty V) := by
  rw [Con.ren_sub,Con.ren_eq_sub]
  congr 1
  funext i x
  cases x

variable {X : Type} {D : Alphabet X}

structure Machine (D : Alphabet X) (r : Nat) where
  Q : Type
  enum : List Q
  all : ∀ q, q ∈ enum
  start : Q
  move : Q → X → Q
  swap : ∀ q a b, ¬ D.dep a b → move (move q a) b = move (move q b) a
  label : Q → Option (Con [] .star)
  fits : ∀ q A, label q = some A → A.Fits r
  keep : ∀ q a A, label q = some A → label (move q a) = some A

def Machine.read (M : Machine D r) (u : List X) := M.label (u.foldl M.move M.start)

/-- Realize every defined output of a finite machine. Unlabelled
states receive their own distinct constructor variables. -/
theorem Machine.realize (M : Machine D r) :
    ∃ (V : List Kind) (S : Action D r V) (P : Con V .star), P.Fits r ∧
      ∀ u A, M.read u = some A → S.run u P = A.ren (fromEmpty V) := by
  let V := slots M.enum
  let name (q : M.Q) := Classical.choose (rowName V M.enum q (M.all q))
  have hn (q : M.Q) : ∀ f : M.Q → Con V .star, row f M.enum (name q) = f q :=
    Classical.choose_spec (rowName V M.enum q (M.all q))
  let paint (q : M.Q) : Con V .star :=
    match M.label q with
    | none => .var (name q)
    | some A => A.ren (fromEmpty V)
  have fit (q : M.Q) : (paint q).Fits r := by
    unfold paint
    cases e : M.label q with
    | none => exact Nat.zero_le _
    | some A => exact (M.fits _ _ e).ren _
  let act (a : X) := row (fun q => paint (M.move q a)) M.enum
  have step (q : M.Q) (a : X) : (paint q).sub (act a) = paint (M.move q a) := by
    cases e : M.label q with
    | none =>
      change (match M.label q with
        | none => Con.var (name q)
        | some A => A.ren (fromEmpty V)).sub (act a) = _
      rw [e]
      exact hn q (fun y => paint (M.move y a))
    | some A =>
      simp only [paint,e,M.keep q a A e]
      exact closedFixed A (act a)
  have eq (a b : X) (e : ¬ D.dep a b) : Commute (act a) (act b) := by
    apply rowCommute
    intro q
    exact (step _ b).trans ((congrArg paint (M.swap q a b e)).trans (step _ a).symm)
  let S : Action D r V := ⟨act,fun a => rowFits _ (fun q => fit (M.move q a)) _,eq⟩
  have path (w : List X) (q : M.Q) :
      S.run w (paint q) = paint (w.foldl M.move q) := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      change S.run w ((paint q).sub (act a)) = _
      rw [step,ih]
      rfl
  refine ⟨V,S,paint M.start,fit _,?_⟩
  intro u A h
  unfold Machine.read at h
  rw [path]
  simp only [paint,h]

end TLCA12.Scheme
