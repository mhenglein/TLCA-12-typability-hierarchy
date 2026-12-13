import TLCA12.SchemeRun
import TLCA12.SchemeTrace

/-!
Endpoints obtained by words in shared substitutions. A declared pair
of independent generators commutes up to constructor β-conversion.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {r : Nat} {V : List Kind} {D : Alphabet X}
  {P : Con V .star} {u v : List X} {t : Tm}

structure Action (D : Alphabet X) (r : Nat) (V : List Kind) where
  op : X → KSub V V
  fits : ∀ a, KSub.Fits r (op a)
  swap : ∀ a b, ¬ D.dep a b → Commute (op a) (op b)

namespace Action
variable (S : Action D r V)

def run : List X → Con V .star → Con V .star
  | [], A => A
  | x::xs, A => run xs (A.sub (S.op x))

theorem apply_append (u v : List X) (A : Con V .star) :
    S.run (u ++ v) A = S.run v (S.run u A) := by
  induction u generalizing A with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem fit (u : List X) (p : P.Fits r) : (S.run u P).Fits r := by
  induction u generalizing P with
  | nil => exact p
  | cons a _ ih => exact ih (p.sub (S.fits a))

theorem conv (u : List X) {A B : Con V .star} (e : A.Conv B) :
    (S.run u A).Conv (S.run u B) := by
  induction u generalizing A B with
  | nil => exact e
  | cons a _ ih => exact ih (e.sub (S.op a))

theorem congr (h : Same D u v) (A : Con V .star) :
    (S.run u A).Conv (S.run v A) := by
  induction h generalizing A with
  | refl => exact .refl _
  | cons _ ih => exact ih _
  | @swap a b w e => exact S.conv w (S.swap a b e A)
  | trans _ _ ih jh => exact .trans (ih A) (jh A)

def seq : List X → KSub V V
  | [] => KSub.identity
  | a::u => fun ⦃_⦄ x => (S.op a x).sub (seq u)

theorem bound (u : List X) : KSub.Fits r (S.seq u) := by
  induction u with
  | nil => exact fun ⦃_⦄ _ h => h
  | cons a _ ih => exact (S.fits a).comp ih

theorem seq_eq (u : List X) (A : Con V .star) :
    A.sub (S.seq u) = S.run u A := by
  induction u generalizing A with
  | nil => exact A.sub_id
  | cons a u ih =>
    rw [run,← ih,Con.sub_sub]
    rfl

theorem commute (h : Apart D u v) : Commute (S.seq u) (S.seq v) := by
  intro A
  simp only [seq_eq]
  rw [← apply_append,← apply_append]
  exact S.congr (exchange h) _

def idle (D : Alphabet X) (r : Nat) (V : List Kind) : Action D r V where
  op _ := KSub.identity
  fits _ := fun ⦃_⦄ _ h => h
  swap _ _ _ _ := .refl _

@[simp] theorem idle_run (u : List X) (A : Con V .star) :
    (idle D r V).run u A = A := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [run,show (idle D r V).op a = KSub.identity from rfl,Con.sub_id,ih]

end Action

/-- One unknown type, one family of substitutions and two specified words. -/
def Arrow (D : Alphabet X) (r : Nat) (u v : List X) (t : Tm) :=
  ∃ (V : List Kind) (S : Action D r V) (P : Con V .star), P.Fits r ∧
    Ranked r [] t (.arr (S.run u P) (S.run v P))

theorem fromEnd (D : Alphabet X) (u v : List X) (e : EndAt r t) : Arrow D r u v t := by
  obtain ⟨V,A,h⟩ := e
  exact ⟨V,.idle ..,A,h.fits.1,by simpa only [Action.idle_run]⟩

variable [DecidableEq X]

theorem compatibleRuns (h : Compatible D u v) (tied : Arrow D r u v t) :
    Runs r t := by
  obtain ⟨V,S,P,p,f⟩ := tied
  obtain ⟨w,x,y,hu,hv,ind⟩ := factor h
  apply commutingRuns (S.fit w p) (S.bound x) (S.bound y) (S.commute ind)
  rw [S.seq_eq,S.seq_eq,← S.apply_append,← S.apply_append]
  exact f.conv (.arr (S.congr hu P) (S.congr hv P)) ⟨S.fit _ p,S.fit _ p⟩

theorem exactOrder (h : Compatible D u v) (r j : Nat) :
    Arrow D r u v (Tm.witness j) ↔ j < r := by
  refine ⟨fun e => (hierarchy r j).2.2.mp (compatibleRuns h e),fun e => fromEnd _ _ _ ?_⟩
  exact (show EndAt (j+1) (Tm.witness j) from ⟨[],_,Positive.witness j⟩).mono e

end TLCA12.Scheme
