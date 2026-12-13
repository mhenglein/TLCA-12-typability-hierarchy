import TLCA12.OffsetTrail

/-! Extend a two-letter action so that finitely many prescribed old
types have preimages under arbitrary words. This includes ports that
appear in no term and even ports that appear in no list of inputs. -/
namespace TLCA12.Offset.Dual
open FomegaCollapse Scheme

variable {X E : Type} {D : Alphabet X} {a b : X} {K L M : List Kind}

structure Table (D : Alphabet X) (a b : X) (K : List Kind) where
  dep : D.dep a b
  act : Action D 0 K
  base : ∀ ⦃j⦄, KVar K j → j.order ≤ 0
  idle : ∀ c, ¬ (c = a ∨ c = b) → act.op c = KSub.identity

namespace Table

theorem ground {Q : Type} (qs : List Q) : ∀ ⦃j⦄, KVar (slots qs) j → j.order ≤ 0 := by
  induction qs with
  | nil => intro j x; cases x
  | cons q qs ih =>
    intro j x
    cases x with
    | top => exact Nat.le_refl _
    | old y => exact ih y

def raise (S : Table D a b K) (r : Nat) : Action D r K where
  op := S.act.op
  fits c := fun ⦃_⦄ x _ => (S.act.fits c x (S.base x)).mono (Nat.zero_le _)
  swap := S.act.swap

theorem run_raise (S : Table D a b K) (r : Nat) (w : List X) (A : Con K .star) :
    (S.raise r).run w A = S.act.run w A := by
  induction w generalizing A with
  | nil => rfl
  | cons c w ih => exact ih _

def Preserves (S : Table D a b K) (T : Table D a b L) (ρ : KRen K L) :=
  ∀ w A, T.act.run w (A.ren ρ) = (S.act.run w A).ren ρ

private def ident (K : List Kind) : KRen K K := fun ⦃_⦄ x => x

private theorem ren_id (A : Con K .star) : A.ren (ident K) = A := by
  rw [Con.ren_eq_sub]
  exact A.sub_id

private theorem keeps (S : Table D a b K) : Preserves S S (ident K) := by
  intro w A
  rw [ren_id,ren_id]

private theorem compose {S : Table D a b K} {T : Table D a b L} {U : Table D a b M}
    {ρ : KRen K L} {τ : KRen L M} (f : Preserves S T ρ) (g : Preserves T U τ) :
    Preserves S U (fun ⦃_⦄ x => τ (ρ x)) := by
  intro w A
  rw [← Con.ren_ren A ρ τ,g,f,Con.ren_ren]

private def push (p : KSub K K) (A : Con K .star) : KSub (.star::K) (.star::K)
  | _, .top => A.ren KRen.wk
  | _, .old x => (p x).ren KRen.wk

variable [DecidableEq X]

private def add (S : Table D a b K) (A : Con K .star) (fit : A.Fits 0) :
    Table D a b (.star::K) where
  dep := S.dep
  act := {
    op := fun c => if c = a ∨ c = b then push (S.act.op c) A else KSub.identity
    fits := by
      intro c
      split
      · intro j x h
        cases x with
        | top => exact fit.ren _
        | old y => exact (S.act.fits c y h).ren _
      · exact fun ⦃_⦄ _ h => h
    swap := by
      intro c d nd P
      split <;> split
      · rename_i k h
        exfalso
        apply nd
        rcases h with rfl|rfl <;> rcases k with e|e <;> subst d
        · exact D.same _
        · exact S.dep
        · exact D.flip S.dep
        · exact D.same _
      all_goals simp only [Con.sub_id]; exact .refl _ }
  base := by
    intro j x
    cases x with
    | top => exact Nat.le_refl _
    | old y => exact S.base y
  idle := fun _ h => ite_eq_right h

private theorem embed (S : Table D a b K) (A : Con K .star) (fit : A.Fits 0) :
    Preserves S (S.add A fit) KRen.wk := by
  intro w P
  induction w generalizing P with
  | nil => rfl
  | cons c w ih =>
    have step : (P.ren KRen.wk).sub ((S.add A fit).act.op c) =
        (P.sub (S.act.op c)).ren (KRen.wk (j := .star)) := by
      by_cases h : c = a ∨ c = b
      · rw [show (S.add A fit).act.op c = push (S.act.op c) A from ite_eq_left h,
          Con.ren_sub,Con.sub_ren]
        rfl
      · rw [(S.add A fit).idle c h,S.idle c h,Con.sub_id,Con.sub_id]
    rw [Action.run,step,ih,Action.run]

theorem preimage (S : Table D a b K) (w : List X) (A : Con K .star) (fit : A.Fits 0) :
    ∃ (L : List Kind) (T : Table D a b L) (ρ : KRen K L) (B : Con L .star),
      Preserves S T ρ ∧ B.Fits 0 ∧ T.act.run w B = A.ren ρ := by
  induction w with
  | nil => exact ⟨K,S,ident K,A,keeps S,fit,(ren_id _).symm⟩
  | cons c w ih =>
    obtain ⟨L,T,ρ,B,f,g,eq⟩ := ih
    by_cases h : c = a ∨ c = b
    · let U := T.add B g
      refine ⟨_,U,_,.var .top,compose f (embed T B g),Nat.le_refl _,?_⟩
      have step : U.act.op c = push (T.act.op c) B := ite_eq_left h
      rw [Action.run,step]
      change U.act.run w (B.ren KRen.wk) = _
      rw [embed T B g w B,eq,Con.ren_ren]
    · refine ⟨L,T,ρ,B,f,g,?_⟩
      rw [Action.run,T.idle c h,Con.sub_id,eq]

theorem cover (S : Table D a b K) (es : List E) (take : E → List X)
    (target : E → Con K .star) (fit : ∀ e, (target e).Fits 0) :
    ∃ (L : List Kind) (T : Table D a b L) (ρ : KRen K L), Preserves S T ρ ∧
      ∀ e ∈ es, ∃ B, B.Fits 0 ∧ T.act.run (take e) B = (target e).ren ρ := by
  induction es with
  | nil => exact ⟨_,S,ident K,keeps S,by simp⟩
  | cons e es ih =>
    obtain ⟨L,T,ρ,f,all⟩ := ih
    obtain ⟨M,U,τ,B,g,ok,eq⟩ := T.preimage (take e) ((target e).ren ρ) ((fit e).ren _)
    refine ⟨M,U,_,compose f g,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact ⟨B,ok,by rw [eq,Con.ren_ren]⟩
    obtain ⟨C,gc,ec⟩ := all j h
    exact ⟨C.ren τ,gc.ren _,by rw [g,ec,Con.ren_ren]⟩

end Table
end TLCA12.Offset.Dual
