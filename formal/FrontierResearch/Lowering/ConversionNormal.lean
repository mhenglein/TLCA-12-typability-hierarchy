import FrontierResearch.Lowering.ConversionCore

/-! Weak normalization for well-kinded type constructors. The logical relation
and the normal-form inversion lemmas are taken from TLCA #5 at
512e7fe7ff105e71fcb361ee328d7f988ece6deb, standalone/Problem5/Work/
Q020Spine.lean and Q023Normalization.lean (MIT). -/

namespace FrontierResearch.Lowering.ConversionNormal

open Problem5 Problem5.Omega ConversionCore

inductive BetaNormal : Ty → Prop where
  | var : BetaNormal (.var n)
  | arr : BetaNormal a → BetaNormal b → BetaNormal (.arr a b)
  | all : BetaNormal b → BetaNormal (.all k b)
  | abs : BetaNormal b → BetaNormal (.abs k b)
  | app : BetaNormal f → BetaNormal a →
      (∀ k b, f ≠ .abs k b) → BetaNormal (.app f a)

theorem normalParEq {t u : Ty} (hn : BetaNormal t) (h : Par t u) : u = t := by
  induction hn generalizing u with
  | var =>
    cases h
    rfl
  | arr hna hnb iha ihb =>
    cases h with
    | arr ha hb =>
      cases iha ha
      cases ihb hb
      rfl
  | all hnb ih =>
    cases h with
    | all hb =>
      cases ih hb
      rfl
  | abs hnb ih =>
    cases h with
    | abs hb =>
      cases ih hb
      rfl
  | app hnf hna noAbs ihf iha =>
    cases h with
    | app hf ha =>
      cases ihf hf
      cases iha ha
      rfl
    | beta hb ha =>
      exact False.elim (noAbs _ _ rfl)

theorem normalStarEq {t u : Ty} (hn : BetaNormal t) (h : Star t u) : u = t := by
  induction h with
  | refl => rfl
  | tail h step ih =>
    cases ih
    exact normalParEq hn step

def Weak (t : Ty) : Prop :=
  ∃ n, BetaNormal n ∧ Conv t n

def Red : Kind → Ty → Prop
  | .star => Weak
  | .arr k j => fun t =>
      Weak t ∧ ∀ (r : Nat → Nat) (a : Ty), Red k a →
        Red j (.app (t.rename r) a)

inductive Neutral : Ty → Prop where
  | var : Neutral (.var n)
  | app : Neutral f → Weak a → Neutral (.app f a)

inductive HeadNeutral : Ty → Prop where
  | var : HeadNeutral (.var n)
  | app : HeadNeutral f → BetaNormal a → HeadNeutral (.app f a)

theorem normalRename {t : Ty} (h : BetaNormal t) (r : Nat → Nat) :
    BetaNormal (t.rename r) := by
  induction h generalizing r with
  | var => exact .var
  | arr _ _ ih₁ ih₂ => exact .arr (ih₁ r) (ih₂ r)
  | all _ ih => exact .all (ih (upRen r))
  | abs _ ih => exact .abs (ih (upRen r))
  | app f a noAbs ihf iha =>
      refine BetaNormal.app (ihf r) (iha r) ?_
      intro k b e
      cases f with
      | var => simp [Ty.rename] at e
      | arr a b => simp [Ty.rename] at e
      | all b => simp [Ty.rename] at e
      | abs b => exact False.elim (noAbs _ _ rfl)
      | app f a => simp [Ty.rename] at e

theorem convRename {t u : Ty} (h : Conv t u) (r : Nat → Nat) :
    Conv (t.rename r) (u.rename r) := by
  induction h generalizing r with
  | refl => exact .refl
  | sym _ ih => exact .sym (ih r)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ r) (ih₂ r)
  | beta =>
    rw [instRename]
    exact .beta
  | arr _ _ ih₁ ih₂ => exact .arr (ih₁ r) (ih₂ r)
  | all _ ih => exact .all (ih (upRen r))
  | abs _ ih => exact .abs (ih (upRen r))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)

theorem weakRename {t : Ty} (h : Weak t) (r : Nat → Nat) :
    Weak (t.rename r) := by
  obtain ⟨n, hn, ht⟩ := h
  exact ⟨n.rename r, normalRename hn r, convRename ht r⟩

theorem weakArr {a b : Ty} (ha : Weak a) (hb : Weak b) :
    Weak (.arr a b) := by
  obtain ⟨a', hna, haa⟩ := ha
  obtain ⟨b', hnb, hbb⟩ := hb
  exact ⟨.arr a' b', .arr hna hnb, .arr haa hbb⟩

theorem weakAll {k : Kind} {a : Ty} (ha : Weak a) :
    Weak (.all k a) := by
  obtain ⟨a', hna, haa⟩ := ha
  exact ⟨.all k a', .all hna, .all haa⟩

theorem weakAbs {k : Kind} {a : Ty} (ha : Weak a) :
    Weak (.abs k a) := by
  obtain ⟨a', hna, haa⟩ := ha
  exact ⟨.abs k a', .abs hna, Conv.abs haa⟩

theorem neutralRename {t : Ty} (h : Neutral t) (r : Nat → Nat) :
    Neutral (t.rename r) := by
  induction h generalizing r with
  | var => exact .var
  | app h ha ih => exact .app (ih r) (weakRename ha r)

theorem headNeutralNotAbs {t : Ty} (h : HeadNeutral t) :
    ∀ k b, t ≠ .abs k b := by
  induction h with
  | var => intro k b e; cases e
  | app _ _ ih => intro k b e; cases e

theorem neutralNormalize {t : Ty} (h : Neutral t) :
    ∃ n, BetaNormal n ∧ Conv t n ∧ HeadNeutral n := by
  induction h with
  | var => exact ⟨.var _, .var, .refl, .var⟩
  | app h ha ih =>
    obtain ⟨f, hnf, htf, hhead⟩ := ih
    obtain ⟨a, hna, hta⟩ := ha
    exact ⟨.app f a, .app hnf hna (headNeutralNotAbs hhead),
      .app htf hta, .app hhead hna⟩

theorem neutralWeak {t : Ty} (h : Neutral t) : Weak t := by
  obtain ⟨n, hn, ht, _⟩ := neutralNormalize h
  exact ⟨n, hn, ht⟩

theorem redWeak {k : Kind} {t : Ty} (h : Red k t) : Weak t := by
  cases k with
  | star => exact h
  | arr k j => exact h.1

theorem redRename : ∀ {k t}, Red k t → ∀ r, Red k (t.rename r) := by
  intro k
  induction k with
  | star =>
    intro t h r
    exact weakRename h r
  | arr k j ihk ihj =>
    intro t h r
    refine ⟨weakRename h.1 r, ?_⟩
    intro s a ha
    rw [tyRR]
    exact h.2 (fun i => s (r i)) a ha

theorem neutralRed : ∀ (k : Kind) {t : Ty}, Neutral t → Red k t := by
  intro k
  induction k with
  | star =>
    intro t ht
    exact neutralWeak ht
  | arr k j ihk ihj =>
    intro t ht
    refine ⟨neutralWeak ht, ?_⟩
    intro r a ha
    apply ihj
    exact .app (neutralRename ht r) (redWeak ha)

def Realizes (s : Nat → Ty) (d : List Kind) : Prop :=
  ∀ i k, d[i]? = some k → Red k (s i)

theorem realizesLift {d : List Kind} {s : Nat → Ty} (l : Kind)
    (rs : Realizes s d) : Realizes (liftSub s) (l :: d) := by
  intro i k entry
  cases i with
  | zero => exact neutralRed k .var
  | succ i =>
    apply redRename (rs i k (by simpa using entry)) Nat.succ

def pushSub (s : Nat → Ty) (r : Nat → Nat) (a : Ty) : Nat → Ty
  | 0 => a
  | n+1 => (s n).rename r

theorem substVarRename (t : Ty) (r : Nat → Nat) :
    t.subst (fun i => .var (r i)) = t.rename r := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | app _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | all k b ih | abs k b ih =>
    simp only [Ty.subst, Ty.rename]
    have e : liftSub (fun i => .var (r i)) =
        (fun i => .var (upRen r i)) := by
      funext i
      cases i <;> rfl
    rw [e, ih]

theorem instantiateAbsSub (t : Ty) (s : Nat → Ty) (r : Nat → Nat) (a : Ty) :
    instantiate ((t.subst (liftSub s)).rename (upRen r)) a =
      t.subst (pushSub s r a) := by
  unfold instantiate pushSub
  rw [tyRS, tySS]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [liftSub, tyRR, tySR, substVarRename, upRen]

theorem renameId (t : Ty) : t.rename id = t := by
  calc
    t.rename id = t.subst (fun i => .var (id i)) := (substVarRename t id).symm
    _ = t := by simpa using tyIdentity t

theorem redConv : ∀ (k : Kind) {t u : Ty}, Red k t → Conv t u → Red k u := by
  intro k
  induction k with
  | star =>
    intro t u ht htu
    obtain ⟨n, hn, htn⟩ := ht
    exact ⟨n, hn, (Conv.sym htu).trans htn⟩
  | arr k j ihk ihj =>
    intro t u ht htu
    refine ⟨?_, ?_⟩
    · obtain ⟨n, hn, htn⟩ := ht.1
      exact ⟨n, hn, (Conv.sym htu).trans htn⟩
    · intro r a ha
      apply ihj (ht.2 r a ha)
      exact Conv.app (convRename htu r) .refl

theorem fundamental {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) {s : Nat → Ty} (rs : Realizes s d) :
    Red k (t.subst s) := by
  induction h generalizing s with
  | var entry => exact rs _ _ entry
  | arr _ _ iha ihb => exact weakArr (iha rs) (ihb rs)
  | all _ ih => exact weakAll (ih (realizesLift _ rs))
  | abs _ ih =>
    rename_i l d0 b0 k0 j0
    have bodyRed := ih (realizesLift l rs)
    refine ⟨weakAbs (redWeak bodyRed), ?_⟩
    intro r a ha
    have pushed : Realizes (pushSub s r a) (l :: d0) := by
      intro i j entry
      cases i with
      | zero =>
        have eq : l = j := by simpa using entry
        cases eq
        exact ha
      | succ i =>
        exact redRename (rs i j (by simpa using entry)) r
    have bodyAppRed := ih pushed
    apply redConv k0 bodyAppRed
    simp only [Ty.subst, Ty.rename]
    rw [← instantiateAbsSub]
    exact .sym .beta
  | app _ _ ihf iha =>
    rename_i d0 f0 k0 j0 a0 hf0 ha0
    have applied := ihf rs |>.2 id (a0.subst s) (iha rs)
    simpa [Ty.subst, renameId] using applied

theorem normalizeKind {d : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) :
    ∃ n, BetaNormal n ∧ Conv t n := by
  let s : Nat → Ty := Ty.var
  have rs : Realizes s d := by
    intro i j entry
    dsimp [s]
    exact neutralRed j .var
  have red := fundamental h rs
  obtain ⟨n, hn, hconv⟩ := redWeak red
  refine ⟨n, hn, ?_⟩
  simpa [s, tyIdentity] using hconv

end FrontierResearch.Lowering.ConversionNormal
