import TLCA12.SchemeStates
import TLCA12.SchemeJudgment

/-!
Independent realization of two closed endpoint types implies
preservation of all unconstrained judgments at the same order.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {r : Nat} {V : List Kind} {D : Alphabet X}
  {u v : List X} {us : List (List X)} {t : Tm}

/-- All inputs may be assigned one arbitrary closed type, and the
output a second arbitrary closed type, using the same path system. -/
def Split (D : Alphabet X) (r : Nat) (us : List (List X)) (v : List X) :=
  ∀ A B : Con [] .star, A.Fits r → B.Fits r →
    ∃ (V : List Kind) (S : Action D r V) (P : Con V .star), P.Fits r ∧
      (∀ u ∈ us, S.run u P = A.ren (fromEmpty V)) ∧ S.run v P = B.ren (fromEmpty V)

theorem Action.fixed (S : Action D r V) (u : List X) (A : Con [] .star) :
    S.run u (A.ren (fromEmpty V)) = A.ren (fromEmpty V) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [Action.run,closedFixed,ih]

/-- A common continuation forces any two closed outcomes to agree up to
conversion. Free variables of the common root need not be closed. -/
theorem join [DecidableEq X] (h : Compatible D u v)
    (S : Action D r V) (P : Con V .star) {A B : Con [] .star}
    (a : (S.run u P).Conv (A.ren (fromEmpty V))) (b : (S.run v P).Conv (B.ren (fromEmpty V))) :
    (A.ren (fromEmpty V)).Conv (B.ren (fromEmpty V)) := by
  obtain ⟨p,x,y,hu,hv,ind⟩ := factor h
  have left := S.conv y (a.symm.trans (S.congr hu P))
  have right := S.conv x (b.symm.trans (S.congr hv P))
  rw [S.fixed,S.apply_append] at left
  rw [S.fixed,S.apply_append] at right
  have eq := S.congr (exchange ind) (S.run p P)
  rw [S.apply_append,S.apply_append] at eq
  exact left.trans (eq.trans right.symm)

theorem obstruct [DecidableEq X] (s : Split D r us v) (hu : u ∈ us) :
    ¬ Compatible D u v := by
  intro h
  obtain ⟨V,S,P,_,a,b⟩ := s (.arr (bot []) (bot [])) (bot []) ⟨botFits,botFits⟩ botFits
  have f := join h S P (A := .arr (bot []) (bot [])) (B := bot [])
    (by rw [a _ hu]; exact .refl _) (by rw [b]; exact .refl _)
  exact f.arr_all

theorem instantiate (s : Split D r us v) :
    Pattern D r us v t ↔ Ordinary r us.length t := by
  refine ⟨forget,?_⟩
  intro h
  obtain ⟨B,g⟩ := inputs h
  obtain ⟨V,S,P,p,a,b⟩ := s _ B botFits g.fits
  refine ⟨V,S,P,p,?_⟩
  have eq : us.map (fun u => S.run u P) = List.replicate us.length (bot V) := by
    have e := List.map_congr_left (f := fun u => S.run u P) (g := fun _ => bot V)
      (l := us) (fun u hu => a u hu)
    rw [e,List.map_const']
  rw [eq,b]
  simpa only [List.map_replicate,show (bot []).ren (fromEmpty V) = bot V from rfl] using
    g.ren (fromEmpty V)

def SomeArrow (r : Nat) (t : Tm) :=
  ∃ (V : List Kind) (A B : Con V .star), Ranked r [] t (.arr A B)

theorem arrow (s : Split D r [u] v) : Arrow D r u v t ↔ SomeArrow r t := by
  constructor
  · rintro ⟨V,S,P,p,f⟩
    exact ⟨V,_,_,f⟩
  · rintro ⟨W,A,B,f⟩
    let σ : KSub W [] := fun ⦃j⦄ _ => Con.dummy [] j
    have g : Ranked r [] t (.arr (A.sub σ) (B.sub σ)) :=
      f.sub σ (fun ⦃_⦄ _ hj => Con.dummy_fits [] hj)
    obtain ⟨V,S,P,p,a,b⟩ := s _ _ g.fits.1 g.fits.2
    refine ⟨V,S,P,p,?_⟩
    rw [a u List.mem_cons_self,b]
    exact g.ren (fromEmpty V)

/-- Use one fresh term variable to expose a single arrow. The original
closed program may have any raw shape, including a redex at its root. -/
theorem someArrowDown {i : Nat} (h : SomeArrow i t) (hr : 1 ≤ r) : SomeArrow r t := by
  obtain ⟨V,A,B,f⟩ := h
  have g : Ranked i [A] (t.ren Nat.succ) (.arr A B) := f.rename _ (by simp)
  have body := Ranked.ap g (Ranked.var (i := 0) rfl f.fits.1)
  obtain ⟨W,Γ,C,len,k⟩ := descend (n := 1) ⟨V,_,_,rfl,body.omega⟩ hr
  obtain ⟨U,R,fn,_⟩ := k.inv_ap
  refine ⟨W,U,R,Ranked.unrename Nat.succ fn ?_⟩
  intro j T hj
  obtain ⟨idx,_⟩ := List.getElem?_eq_some_iff.mp hj
  omega

end TLCA12.Scheme
