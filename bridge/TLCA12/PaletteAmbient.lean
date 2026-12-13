import TLCA12.OffsetClose

/-! Each call can finish under its own prefix of generalizations.
Embed the finitely many prefixes into one list. Closing the extra
parameters does not change the variable-use relation in either direction. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme

variable {V W Z : List Kind} {r : Nat} {C : Type}

structure Padding (r : Nat) (V W : List Kind) where
  up : KRen V W
  down : KSub W V
  fit : KSub.Fits r down
  back : ∀ ⦃j⦄ (x : KVar V j), down (up x) = .var x

namespace Padding

def identity (r : Nat) (V : List Kind) : Padding r V V :=
  ⟨fun ⦃_⦄ x => x,KSub.identity,fun ⦃_⦄ _ h => h,fun ⦃_⦄ _ => rfl⟩

def add (j : Kind) (r : Nat) (V : List Kind) : Padding r V (j :: V) where
  up := KRen.wk
  down := KSub.first (Con.dummy V j)
  fit := by
    intro i x hi
    cases x with
    | top => exact Con.dummy_fits _ hi
    | old => exact hi
  back := fun ⦃_⦄ _ => rfl

def comp (e : Padding r V W) (d : Padding r W Z) : Padding r V Z where
  up := fun ⦃_⦄ x => d.up (e.up x)
  down := fun ⦃_⦄ x => (d.down x).sub e.down
  fit := d.fit.comp e.fit
  back := by
    intro i x
    rw [d.back]
    exact e.back x

def lift (j : Kind) (e : Padding r V W) : Padding r (j::V) (j::W) where
  up := e.up.lift j
  down := e.down.lift j
  fit := e.fit.lift _
  back := by
    intro i x
    cases x with
    | top => rfl
    | old => simp only [KRen.lift,KSub.lift,e.back]; rfl

def right (r : Nat) (W : List Kind) : (V : List Kind) → Padding r W (V ++ W)
  | [] => identity r W
  | j :: xs => (right r W xs).comp (add j r _)

def left (r : Nat) (W : List Kind) : (V : List Kind) → Padding r V (V ++ W)
  | [] => ⟨fromEmpty _,fun ⦃j⦄ _ => Con.dummy [] j,
      fun ⦃_⦄ _ h => Con.dummy_fits _ h,fun ⦃_⦄ x => nomatch x⟩
  | j :: xs => lift j (left r W xs)

theorem common (L : C → List Kind) (b : ∀ c, Bounded r (L c))
    (xs : List C) (all : ∀ c, c ∈ xs) :
    ∃ W, Bounded r W ∧ Nonempty (∀ c, Padding r (L c) W) := by
  have loop (ys : List C) : ∃ W, Bounded r W ∧ ∀ c ∈ ys, Nonempty (Padding r (L c) W) := by
    induction ys with
    | nil => exact ⟨[],by simp [Bounded],by simp⟩
    | cons x ys ih =>
      obtain ⟨W,ok,h⟩ := ih
      refine ⟨L x ++ W,?_,?_⟩
      · intro j hj
        exact (List.mem_append.mp hj).elim (b x j) (ok j)
      · intro y hy
        rcases List.mem_cons.mp hy with eq | mem
        · subst y
          exact ⟨left r W _⟩
        · obtain ⟨e⟩ := h y mem
          exact ⟨e.comp (right r W _)⟩
  obtain ⟨W,ok,h⟩ := loop xs
  exact ⟨W,ok,⟨fun c => Classical.choice (h c (all c))⟩⟩

theorem restore (e : Padding r V W) (T : Con V .star) : (T.ren e.up).sub e.down = T := by
  rw [Con.ren_sub]
  refine Eq.trans ?_ (Con.sub_id T)
  congr 1
  funext j x
  exact e.back x

end Padding

structure Instance (W : List Kind) where
  ctx : List Kind
  sub : KSub W ctx
  bounded : Bounded 1 ctx
  fits : KSub.Fits 1 sub

namespace Instance

def ty (i : Instance W) (P : Con W .star) := close (P.sub i.sub)

theorem fit (i : Instance W) {P : Con W .star} (hp : P.Fits 1) : (i.ty P).Fits 1 :=
  close_fits i.bounded (hp.sub i.fits)

def extend (i : Instance W) (e : Padding 1 i.ctx V) : KSub W V :=
  fun ⦃_⦄ x => (i.sub x).ren e.up

theorem fitsExtend (i : Instance W) (e : Padding 1 i.ctx V) :
    KSub.Fits 1 (i.extend e) := fun ⦃_⦄ x hx => (i.fits x hx).ren _

theorem both (i : Instance W) (e : Padding 1 i.ctx V) (b : Bounded 1 V)
    {P : Con W .star} (hp : P.Fits 1) :
    Ranked 1 [i.ty P] (.var 0) (close (P.sub (i.extend e))) ∧
    Ranked 1 [close (P.sub (i.extend e))] (.var 0) (i.ty P) := by
  have eq : P.sub (i.extend e) = (P.sub i.sub).ren e.up := (Con.sub_ren ..).symm
  rw [eq]
  constructor
  · apply introduce b
    rw [Con.ren_eq_sub (P.sub i.sub) e.up]
    exact eliminate (P := P.sub i.sub) i.bounded
      (.var rfl ((i.fit hp).ren _)) e.up.toSub (fun ⦃_⦄ _ h => h)
  · apply introduce i.bounded
    have f := close_fits b ((hp.sub i.fits).ren e.up)
    have h := eliminate (P := (P.sub i.sub).ren e.up) b
      (Ranked.var (Γ := [(close ((P.sub i.sub).ren e.up)).ren (fromEmpty i.ctx)])
        (i := 0) rfl (f.ren _)) e.down e.fit
    rwa [e.restore] at h

end Instance
end TLCA12.Offset.Palette
