import TLCA12.WalkNormalSub

/-! Act on a whole field before projecting. This preserves the
body across any number of uses, with no shared input chosen by
inverting those uses individually. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Scheme

variable {X : Type} {K : List Kind} {D : Alphabet X} {r n i : Nat}
  {A B P Q : Con K .star} {Γ : OCtx K} {m t : Tm}

theorem plugRen (m t : Tm) (ρ : Nat → Nat) :
    (plug m t).ren ρ = plug m (t.ren ρ) := renameSub ..

theorem supply (body : Ranked r [P] m Q) (arg : Ranked r Γ t P) :
    Ranked r Γ (plug m t) Q := by
  apply body.cut
  intro i U h _
  cases i with
  | zero =>
    have e : P = U := by simpa using h
    exact e ▸ arg
  | succ i => simp at h

theorem takeField (atI : Γ[i]? = some P)
    (h : Ranked r Γ (plug m (project n (.var i))) Q) :
    Ranked r [P] (plug m (project n (.var 0))) Q := by
  apply alone atI
  rw [plugRen,project_ren]
  exact h

theorem send (S : Action D r K) (a b : List X) (T : Fin n → Con K .star)
    (j : Fin n) (clean : plug m (.var 0) = m)
    (prod : Ranked r (List.ofFn T) (pack n) A)
    (edge : Ranked r [S.run a A] (.var 0) (S.run b B))
    (read : Ranked r [B] (plug m (project j.val (.var 0))) Q) :
    Ranked r [S.run a (T j)] m (S.run b Q) := by
  have select := changeInput edge (act read S b)
  let Δ := (List.ofFn T).map (Con.sub (S.seq a))
  have arg : Ranked r Δ (pack n) (S.run a A) := by
    simpa only [Action.seq_eq] using prod.sub (S.seq a) (S.bound a)
  have h := supply select arg
  unfold plug at h
  rw [twice,project_cut,Tm.sub] at h
  have step : Steps (plug m (project j.val (pack n))) (plug m (.var j.val)) :=
    reduction m (fun _ => project_steps j.isLt)
  have atJ : Δ[j.val]? = some (S.run a (T j)) := by
    simp only [Δ,List.getElem?_map,get T j,Option.map_some,Action.seq_eq]
  apply alone atJ
  have e := plugRen m (.var 0) (isolate j.val Δ.length)
  rw [clean] at e
  rw [e]
  exact step.ranked h

end TLCA12.Offset.Fold.Walk
