import TLCA12.LiftSiteLocal
import TLCA12.LiftSiteCopies

/-! Combine one simultaneous substitution witness for each source variable.
The parameter blocks are disjoint, so the corresponding actions commute. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite
open Palette

variable {X : Type} {r : Nat} {V W : List Kind} {D : Alphabet X}

def sumSub (s : KSub V V) (t : KSub W W) : KSub (V ++ W) (V ++ W) :=
  appendSub
    (fun ⦃_⦄ x => (s x).ren (localRen V W))
    (fun ⦃_⦄ x => (t x).ren (outerRen V W))

theorem sumSub_left (s : KSub V V) (t : KSub W W) {j : Kind} (x : KVar V j) :
    sumSub s t (localRen V W x) = (s x).ren (localRen V W) := by
  exact appendLeft _ _ _

theorem sumSub_right (s : KSub V V) (t : KSub W W) {j : Kind} (x : KVar W j) :
    sumSub s t (outerRen V W x) = (t x).ren (outerRen V W) := by
  exact appendRight _ _ _

theorem splitVar {j : Kind} (x : KVar (V ++ W) j) :
    (∃ y : KVar V j, localRen V W y = x) ∨
      (∃ y : KVar W j, outerRen V W y = x) := by
  induction V with
  | nil =>
    exact .inr ⟨x, by cases x <;> rfl⟩
  | cons k V ih =>
    cases x with
    | top => exact .inl ⟨.top, rfl⟩
    | old x =>
      rcases ih x with ⟨y, hy⟩ | ⟨y, hy⟩
      · have e : localRen (k :: V) W (.old y) = .old (localRen V W y) := by rfl
        exact .inl ⟨.old y, e ▸ congrArg KVar.old hy⟩
      · have e : outerRen (k :: V) W y = .old (outerRen V W y) := by rfl
        exact .inr ⟨y, e ▸ congrArg KVar.old hy⟩

theorem sumSub_fits {s : KSub V V} {t : KSub W W}
    (hs : KSub.Fits r s) (ht : KSub.Fits r t) : KSub.Fits r (sumSub s t) := by
  apply appendFits
  · intro j x hx
    exact (hs x hx).ren _
  · intro j x hx
    exact (ht x hx).ren _

theorem sumSub_left_sub {j : Kind} (s : KSub V V) (t : KSub W W) (A : Con V j) :
    (A.ren (localRen V W)).sub (sumSub s t) = (A.sub s).ren (localRen V W) := by
  rw [Con.ren_sub]
  rw [Con.sub_ren]
  congr 1
  funext i x
  exact sumSub_left s t x

theorem sumSub_right_sub {j : Kind} (s : KSub V V) (t : KSub W W) (A : Con W j) :
    (A.ren (outerRen V W)).sub (sumSub s t) = (A.sub t).ren (outerRen V W) := by
  rw [Con.ren_sub]
  rw [Con.sub_ren]
  congr 1
  funext i x
  exact sumSub_right s t x

theorem sumSub_commute (S : Action D r V) (T : Action D r W)
    (a b : X) (dep : ¬ D.dep a b) :
    Scheme.Commute (sumSub (S.op a) (T.op a)) (sumSub (S.op b) (T.op b)) := by
  intro A
  rw [Con.sub_sub, Con.sub_sub]
  apply Con.sub_congr
  intro j x
  rcases splitVar x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [sumSub_left, sumSub_left, Con.ren_sub, Con.ren_sub]
    simp only [sumSub_left]
    rw [← Con.sub_ren, ← Con.sub_ren]
    simpa only [Action.seq, Con.sub_id] using
      (images S (Same.swap (u := []) dep) y).ren (localRen V W)
  · rw [sumSub_right, sumSub_right, Con.ren_sub, Con.ren_sub]
    simp only [sumSub_right]
    rw [← Con.sub_ren, ← Con.sub_ren]
    simpa only [Action.seq, Con.sub_id] using
      (images T (Same.swap (u := []) dep) y).ren (outerRen V W)

def sumAction (S : Action D r V) (T : Action D r W) : Action D r (V ++ W) where
  op a := sumSub (S.op a) (T.op a)
  fits a := sumSub_fits (S.fits a) (T.fits a)
  swap a b h := sumSub_commute S T a b h

theorem closedLocal {j : Kind} (A : Con [] j) :
    (A.ren (fromEmpty V)).ren (localRen V W) = A.ren (fromEmpty (V ++ W)) := by
  rw [Con.ren_ren]
  congr 1
  funext i x
  cases x

theorem closedOuter {j : Kind} (A : Con [] j) :
    (A.ren (fromEmpty W)).ren (outerRen V W) = A.ren (fromEmpty (V ++ W)) := by
  rw [Con.ren_ren]
  congr 1
  funext i x
  cases x

theorem sumAction_seq_left (S : Action D r V) (T : Action D r W)
    (u : List X) {j : Kind} (A : Con V j) :
    (A.ren (localRen V W)).sub ((sumAction S T).seq u) =
      (A.sub (S.seq u)).ren (localRen V W) := by
  induction u generalizing A with
  | nil => simp only [Action.seq, Con.sub_id]
  | cons a u ih =>
    simp only [Action.seq]
    rw [← Con.sub_sub]
    change Con.sub ((sumAction S T).seq u)
      ((A.ren (localRen V W)).sub (sumSub (S.op a) (T.op a))) = _
    rw [sumSub_left_sub]
    simpa only [Con.sub_sub] using ih (A := A.sub (S.op a))

theorem sumAction_seq_right (S : Action D r V) (T : Action D r W)
    (u : List X) {j : Kind} (A : Con W j) :
    (A.ren (outerRen V W)).sub ((sumAction S T).seq u) =
      (A.sub (T.seq u)).ren (outerRen V W) := by
  induction u generalizing A with
  | nil => simp only [Action.seq, Con.sub_id]
  | cons a u ih =>
    simp only [Action.seq]
    rw [← Con.sub_sub]
    change Con.sub ((sumAction S T).seq u)
      ((A.ren (outerRen V W)).sub (sumSub (S.op a) (T.op a))) = _
    rw [sumSub_right_sub]
    simpa only [Con.sub_sub] using ih (A := A.sub (T.op a))

theorem combine {C X : Type} {r : Nat} {K : List Kind} {D : Alphabet X}
    {f : C → KSub K []} {R : List X → C → Prop} (b : Bounded r K)
    (h : ∀ ⦃j⦄ (x : KVar K j),
      ∃ (V : List Kind) (S : Action D r V) (U : Con V j), U.Fits r ∧
        ∀ u c, R u c → U.sub (S.seq u) = (f c x).ren (fromEmpty V)) :
    ∃ (W : List Kind) (S : Action D r W) (g : KSub K W),
      KSub.Fits r g ∧
        ∀ u c, R u c → ∀ ⦃j⦄ (x : KVar K j),
          (g x).sub (S.seq u) = (f c x).ren (fromEmpty W) := by
  induction K with
  | nil =>
    refine ⟨[], .idle D r [], KSub.identity, ?_, ?_⟩
    · intro j x hj
      cases x
    · intro u c hc j x
      cases x
  | cons j K ih =>
    obtain ⟨V, S, U, hU, eU⟩ := h (.top)
    let ft : C → KSub K [] := fun c => fun ⦃k⦄ x => f c (.old x)
    have bt : Bounded r K := fun k hk => b k (List.mem_cons_of_mem _ hk)
    have ht : ∀ ⦃k⦄ (x : KVar K k),
        ∃ (V : List Kind) (S : Action D r V) (U : Con V k), U.Fits r ∧
          ∀ u c, R u c → U.sub (S.seq u) = (ft c x).ren (fromEmpty V) := by
      intro k x
      obtain ⟨V, S, U, hU, eU⟩ := h (.old x)
      exact ⟨V, S, U, hU, fun u c hc => eU u c hc⟩
    obtain ⟨W, T, g, hg, eg⟩ := ih bt ht
    let S' := sumAction S T
    let g' : KSub (j :: K) (V ++ W) := fun ⦃k⦄ x =>
      match x with
      | .top => U.ren (localRen V W)
      | .old y => (g y).ren (outerRen V W)
    refine ⟨V ++ W, S', g', ?_, ?_⟩
    · intro k x hk
      cases x with
      | top => exact hU.ren _
      | old y => exact (hg y hk).ren _
    · intro u c hc k x
      cases x with
      | top =>
        rw [show g' (.top : KVar (j :: K) j) = U.ren (localRen V W) from rfl]
        rw [sumAction_seq_left, eU u c hc, closedLocal]
      | old y =>
        rw [show g' (.old y) = (g y).ren (outerRen V W) from rfl]
        rw [sumAction_seq_right, eg u c hc y, closedOuter]

end TLCA12.Offset.Spectrum
