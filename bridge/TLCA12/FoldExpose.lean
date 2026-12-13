import TLCA12.FoldLayout
import TLCA12.FoldTuple

/-! Recover a variable judgement by cutting an arbitrarily typed
tuple into an arbitrarily typed projection, after acting on the two
derivations separately. No inversion on a product type is needed. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse Scheme

variable {X : Type} {K : List Kind} {D : Alphabet X} {r n i : Nat}
  {A B P Q : Con K .star} {Γ : OCtx K} {m : Tm}

def isolate (i k : Nat) : Nat → Nat
  | 0 => i
  | _+1 => k

theorem alone (atI : Γ[i]? = some P) (h : Ranked r Γ (m.ren (isolate i Γ.length)) Q) :
    Ranked r [P] m Q := by
  apply Ranked.unrename (isolate i Γ.length) h
  intro j T hj
  cases j with
  | zero => simpa [isolate,atI] using hj
  | succ j => simp [isolate] at hj

theorem oneProjection (atI : Γ[i]? = some P)
    (h : Ranked r Γ (project n (.var i)) Q) :
    Ranked r [P] (project n (.var 0)) Q := by
  apply alone atI
  rw [project_ren]
  exact h

theorem expose (S : Action D r K) (a b : List X) (T : Fin n → Con K .star) (j : Fin n)
    (prod : Ranked r (List.ofFn T) (pack n) A)
    (edge : Ranked r [S.run a A] (.var 0) (S.run b B))
    (read : Ranked r [B] (project j.val (.var 0)) Q) :
    Ranked r [S.run a (T j)] (.var 0) (S.run b Q) := by
  have select := changeInput edge (act read S b)
  let Δ := (List.ofFn T).map (Con.sub (S.seq a))
  have arg : Ranked r Δ (pack n) (S.run a A) := by
    simpa only [Action.seq_eq] using prod.sub (S.seq a) (S.bound a)
  have h : Ranked r Δ ((project j.val (.var 0)).sub (fun _ => pack n)) (S.run b Q) := by
    apply select.cut
    intro k C hC _
    cases k with
    | zero =>
      have eq : S.run a A = C := by simpa using hC
      exact eq ▸ arg
    | succ k => simp at hC
  rw [project_cut,Tm.sub] at h
  have atJ : Δ[j.val]? = some (S.run a (T j)) := by
    simp only [Δ,List.getElem?_map,get T j,Option.map_some,Action.seq_eq]
  exact alone atJ ((project_steps j.isLt).ranked h)

end TLCA12.Offset.Fold
