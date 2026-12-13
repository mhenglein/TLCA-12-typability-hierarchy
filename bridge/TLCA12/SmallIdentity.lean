import TLCA12.SmallRigid

/-! A thirteen-node separator between System F and order one. -/
namespace TLCA12.Small.Identity
open FomegaCollapse Tm Positive

def seedId := Tm.lam (.var 0)
def constant := Tm.lam (.ap (.var 1) (.var 1))
def witness := Tm.lam (.lam (.ap (.ap (.var 1) seedId) (.ap (.var 1) (.lam (.ap (.var 1) (.var 1))))))

theorem reduce (r : Nat) :
    EndAt r witness ↔ Scheme.Solution r [.step seedId,.step constant] := by
  rw [← Scheme.iff_solution]
  rfl

theorem negative : ¬ EndAt 0 witness := by
  intro h
  obtain ⟨_,_,_,f,items⟩ := (reduce _).mp h
  obtain ⟨_,_,a⟩ := items (.step seedId) (by simp)
  obtain ⟨_,_,b⟩ := items (.step constant) (by simp)
  exact Left.impossible f a b

private abbrev V := [κ 1]
private abbrev H : Con V (κ 1) := .var .top
private abbrev P := L 1 H
private def set (g : Con V (κ 1)) : KSub V V
  | _, .top => g
  | _, .old y => nomatch y

private theorem use {m : Tm} {g : Con V (κ 1)} (hg : g.Fits 1)
    (t : Ranked 1 [P] m (L 1 g)) : Scheme.Step 1 P m := by
  refine ⟨set g,?_,?_⟩
  · intro _ x _
    cases x with
    | top => exact hg
    | old y => cases y
  · rw [show P = L 1 H from rfl,L_sub]
    exact t

private theorem hp : P.Fits 1 := L_fits (Nat.le_refl _) (Nat.le_refl 1)

private theorem identityStep : Scheme.Step 1 P seedId := by
  let g : Con V (κ 1) := .lam (.var .top)
  have hg : g.Fits 1 := ⟨Nat.le_refl 1,Nat.zero_le _⟩
  apply use hg
  have a : Ranked 1 [P] seedId (J V) :=
    .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)
  exact a.conv (.all (.arr (.refl _) (.symm (.beta _ _)))) (L_fits (Nat.le_refl _) hg)

private theorem constantStep : Scheme.Step 1 P constant := by
  let g : Con V (κ 1) := .lam ((H.ap P).ren KRen.wk)
  have body : (H.ap P).Fits 1 := ⟨Nat.le_refl 1,hp⟩
  have hg : g.Fits 1 := ⟨Nat.le_refl 1,body.ren _⟩
  apply use hg
  let X : Con (.star::V) .star := .var .top
  have f : Ranked 1 [X,P.ren KRen.wk] (.var 1) (P.ren KRen.wk) :=
    .var rfl (hp.ren _)
  have ff : Ranked 1 [X,P.ren KRen.wk] (.ap (.var 1) (.var 1)) ((H.ap P).ren KRen.wk) :=
    .ap (.inst (P.ren KRen.wk) f (hp.ren _)) f
  have a : Ranked 1 [P] constant (.all .star (.arr X ((H.ap P).ren KRen.wk))) :=
    .gen (.lam ff (Nat.zero_le _)) (Nat.zero_le _)
  exact a.conv (.all (.arr (.refl _) (.symm (.beta _ _)))) (L_fits (Nat.le_refl _) hg)

theorem positive : EndAt 1 witness := by
  apply (reduce _).mpr
  exact ⟨V,P,by simp [Scheme.Bounded,V],hp,List.forall_mem_cons.mpr
    ⟨identityStep,List.forall_mem_cons.mpr ⟨constantStep,by simp⟩⟩⟩

theorem exact_order (i : Nat) : EndAt i witness ↔ 0 < i := by
  cases i with
  | zero => simp [negative]
  | succ i => exact ⟨fun _ => Nat.zero_lt_succ _,fun h => positive.mono h⟩

theorem nodes : witness.nodes = 13 := rfl
theorem closed : witness.Below 0 := by simp [witness,seedId,Below]
theorem normal : witness.Normal := by simp [witness,seedId,Normal]
theorem ordinary : ∃ A : Con [] .star, Ranked 0 [] witness A := normal_typable closed normal

end TLCA12.Small.Identity
