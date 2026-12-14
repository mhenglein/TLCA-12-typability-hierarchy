import TLCA12.PairShapeLift

/-! A fitting constructor substitution can be realized on a fresh copy
as a positive power. A cycle of copies wraps back to the first one.
No variables of higher order are introduced. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {K L : List Kind} {r m n : Nat} {Q : Type}

def advance (i : Fin (m+1)) : Fin (m+1) :=
  if h : i.val < m then ⟨i.val+1, Nat.succ_lt_succ h⟩ else 0

def applyLast (s : KSub K K) (i : Fin (m+1)) : KSub K K :=
  if i.val < m then KSub.identity else s

def steps (s : KSub K K) : Nat → Con K .star → Con K .star
  | 0, A => A
  | k+1, A => (steps s k A).sub s

theorem cycle (p : Copies r Q K L) (f : Fin (m+1) → Q) (s : KSub K K) (u : KSub L L)
    (step : ∀ (i : Fin (m+1)) (A : Con K .star),
      (A.ren (p.put (f i))).sub u = (A.sub (applyLast s i)).ren (p.put (f (advance i))))
    (A : Con K .star) :
    steps u (m+1) (A.ren (p.put (f 0))) = (A.sub s).ren (p.put (f 0)) := by
  have pre (k : Nat) (h : k ≤ m) :
      steps u k (A.ren (p.put (f 0))) = A.ren (p.put (f ⟨k,Nat.lt_succ_of_le h⟩)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have lt : k < m := h
      rw [steps,ih (Nat.le_of_lt lt),step]
      simp only [applyLast,advance,ite_eq_left lt,dite_eq_left lt,Con.sub_id]
  rw [steps,pre m (Nat.le_refl m),step]
  simp [applyLast,advance]

theorem fitsLast {s : KSub K K} (h : KSub.Fits r s) (i : Fin (m+1)) :
    KSub.Fits r (applyLast s i) := by
  unfold applyLast
  split
  · exact fun ⦃_⦄ _ hx => hx
  · exact h

theorem roots (b : Bounded r K) (m n : Nat) {s t : KSub K K}
    (hs : KSub.Fits r s) (ht : KSub.Fits r t) (comm : Commute s t) :
    ∃ (L : List Kind) (ρ : KRen K L) (u v : KSub L L), Bounded r L ∧
      KSub.Fits r u ∧ KSub.Fits r v ∧ Commute u v ∧
      (∀ A : Con K .star, steps u (m+1) (A.ren ρ) = (A.sub s).ren ρ) ∧
      (∀ A : Con K .star, steps v (n+1) (A.ren ρ) = (A.sub t).ren ρ) := by
  have fin (k : Nat) : FiniteGraph (Fin (k+1)) :=
    ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
  obtain ⟨L,⟨p⟩⟩ := copies b (Palette.finiteProd (fin m) (fin n))
  obtain ⟨u,hu⟩ := liftMove p (fun z => (advance z.1,z.2)) (fun z => applyLast s z.1)
    (fun z => fitsLast hs z.1)
  obtain ⟨v,hv⟩ := liftMove p (fun z => (z.1,advance z.2)) (fun z => applyLast t z.2)
    (fun z => fitsLast ht z.2)
  refine ⟨L,p.put (0,0),u,v,p.bounded,hu.fit,hv.fit,hu.square hv (fun _ => rfl) ?_,
    cycle p (fun i => (i,0)) s u (fun i A => hu.step (i,0) A),
    cycle p (fun i => (0,i)) t v (fun i A => hv.step (0,i) A)⟩
  rintro ⟨i,j⟩ A
  change ((A.sub (applyLast s i)).sub (applyLast t j)).Conv
    ((A.sub (applyLast t j)).sub (applyLast s i))
  unfold applyLast
  split <;> split
  · exact .refl _
  · simp only [Con.sub_id]; exact .refl _
  · simp only [Con.sub_id]; exact .refl _
  · exact comm _

end TLCA12.Offset.PairShape
