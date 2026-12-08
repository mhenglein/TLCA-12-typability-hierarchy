import FrontierResearch.Problem5.Omega

/-! Constructor Church–Rosser for the raw Fω syntax. The parallel reduction proof
comes from TLCA #5, commit 512e7fe7ff105e71fcb361ee328d7f988ece6deb,
standalone/Problem5/Work/Q006Confluence.lean (MIT). We retain the declarations
needed to turn a conversion into a common reduct and back. -/

namespace FrontierResearch.Lowering.ConversionCore

open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega

inductive Par : Ty → Ty → Prop where
  | var : Par (.var n) (.var n)
  | arr : Par a c → Par b d → Par (.arr a b) (.arr c d)
  | all : Par a b → Par (.all k a) (.all k b)
  | abs : Par a b → Par (.abs k a) (.abs k b)
  | app : Par f g → Par a b → Par (.app f a) (.app g b)
  | beta : Par b b' → Par a a' →
      Par (.app (.abs k b) a) (instantiate b' a')

theorem parRefl : ∀ t : Ty, Par t t := by
  intro t
  induction t with
  | var => exact .var
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | all _ _ ih => exact .all ih
  | abs _ _ ih => exact .abs ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

theorem tyRR (t : Ty) (r s : Nat → Nat) :
    (t.rename r).rename s = t.rename (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.rename, l, u]
  | all k b ih | abs k b ih =>
    simp only [Ty.rename, ih]
    congr 2
    funext i
    cases i <;> rfl

theorem tySR (t : Ty) (r : Nat → Nat) (s : Nat → Ty) :
    (t.rename r).subst s = t.subst (fun i => s (r i)) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.rename, Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Ty.rename, Ty.subst, ih]
    congr 2
    funext i
    cases i <;> rfl

theorem tyRS (t : Ty) (s : Nat → Ty) (r : Nat → Nat) :
    (t.subst s).rename r = t.subst (fun i => (s i).rename r) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.rename, Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Ty.rename, Ty.subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [liftSub, tyRR, upRen]

theorem tySS (t : Ty) (r s : Nat → Ty) :
    (t.subst r).subst s = t.subst (fun i => (r i).subst s) := by
  induction t generalizing r s with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    simp only [Ty.subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [liftSub, tySR, tyRS]

theorem tyIdentity (t : Ty) : t.subst Ty.var = t := by
  induction t with
  | var => rfl
  | arr _ _ l u | app _ _ l u => simp [Ty.subst, l, u]
  | all k b ih | abs k b ih =>
    have e : liftSub Ty.var = Ty.var := by
      funext i
      cases i <;> rfl
    simp [Ty.subst, e, ih]

theorem instSub (a b : Ty) (s : Nat → Ty) :
    (instantiate b a).subst s = instantiate (b.subst (liftSub s)) (a.subst s) := by
  simp only [instantiate, tySS]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [liftSub, tySR, tyIdentity, Ty.subst]

theorem instRename (b a : Ty) (r : Nat → Nat) :
    (instantiate b a).rename r = instantiate (b.rename (upRen r)) (a.rename r) := by
  unfold instantiate
  calc
    (b.subst (fun | 0 => a | n+1 => .var n)).rename r =
        b.subst (fun i => ((fun | 0 => a | n+1 => .var n) i).rename r) :=
      tyRS b _ r
    _ = (b.rename (upRen r)).subst (fun | 0 => a.rename r | n+1 => .var n) := by
      rw [tySR]
      congr 2
      funext i
      cases i <;> rfl

mutual
  theorem parRename {t u : Ty} (h : Par t u) (r : Nat → Nat) :
      Par (t.rename r) (u.rename r) := by
    induction h generalizing r with
    | var => exact .var
    | arr _ _ ih₁ ih₂ => exact .arr (ih₁ r) (ih₂ r)
    | all _ ih => exact .all (ih (upRen r))
    | abs _ ih => exact .abs (ih (upRen r))
    | app _ _ ih₁ ih₂ => exact .app (ih₁ r) (ih₂ r)
    | beta _ _ ihb iha =>
      rw [instRename]
      exact .beta (ihb (upRen r)) (iha r)
  theorem parSub {t u : Ty} (h : Par t u) {s r : Nat → Ty}
      (hs : ∀ i, Par (s i) (r i)) :
      Par (t.subst s) (u.subst r) := by
    induction h generalizing s r with
    | var => exact hs _
    | arr _ _ ih₁ ih₂ => exact .arr (ih₁ hs) (ih₂ hs)
    | all _ ih =>
      exact .all (ih (fun i => by
        cases i with
        | zero => exact .var
        | succ i => exact parRename (hs i) Nat.succ))
    | abs _ ih =>
      exact .abs (ih (fun i => by
        cases i with
        | zero => exact .var
        | succ i => exact parRename (hs i) Nat.succ))
    | app _ _ ih₁ ih₂ => exact .app (ih₁ hs) (ih₂ hs)
    | beta _ _ ihb iha =>
      rw [instSub]
      exact .beta (ihb (fun i => by
        cases i with
        | zero => exact .var
        | succ i => exact parRename (hs i) Nat.succ)) (iha hs)

end

theorem parInst {b b' a a' : Ty} (hb : Par b b') (ha : Par a a') :
    Par (instantiate b a) (instantiate b' a') := by
  unfold instantiate
  exact parSub hb (fun i => by
    cases i with
    | zero => exact ha
    | succ i => exact .var)

theorem parDiamond {t u v : Ty} (h₁ : Par t u) (h₂ : Par t v) :
    ∃ w, Par u w ∧ Par v w := by
  induction h₁ generalizing v with
  | var =>
    cases h₂
    exact ⟨_, .var, .var⟩
  | arr h₁ h₂ ih₁ ih₂ =>
    cases h₂ with
    | arr h₃ h₄ =>
      obtain ⟨w₁, hu₁, hv₁⟩ := ih₁ h₃
      obtain ⟨w₂, hu₂, hv₂⟩ := ih₂ h₄
      exact ⟨.arr w₁ w₂, .arr hu₁ hu₂, .arr hv₁ hv₂⟩
  | all h ih =>
    cases h₂ with
    | all h₂ =>
      obtain ⟨w, hu, hv⟩ := ih h₂
      exact ⟨Ty.all _ w, Par.all hu, Par.all hv⟩
  | abs h ih =>
    cases h₂ with
    | abs h₂ =>
      obtain ⟨w, hu, hv⟩ := ih h₂
      exact ⟨Ty.abs _ w, Par.abs hu, Par.abs hv⟩
  | app h₁ h₂ ih₁ ih₂ =>
    cases h₂ with
    | app h₃ h₄ =>
      obtain ⟨w₁, hu₁, hv₁⟩ := ih₁ h₃
      obtain ⟨w₂, hu₂, hv₂⟩ := ih₂ h₄
      exact ⟨.app w₁ w₂, .app hu₁ hu₂, .app hv₁ hv₂⟩
    | beta h₃ h₄ =>
      cases h₁ with
      | abs h₁ =>
        obtain ⟨w₁, hu₁, hv₁⟩ := ih₁ (.abs h₃)
        obtain ⟨w₂, hu₂, hv₂⟩ := ih₂ h₄
        cases hu₁ with
        | abs hu₁ =>
          cases hv₁ with
          | abs hv₁ =>
            rename_i a0 b3 b0 b1 a1 k1 b2 common
            refine ⟨instantiate common w₂, ?_, ?_⟩
            · exact .beta hu₁ hu₂
            · exact parInst hv₁ hv₂
  | beta h₁ h₂ ih₁ ih₂ =>
    cases h₂ with
    | app h₃ h₄ =>
      cases h₃ with
      | abs h₃ =>
        obtain ⟨w₁, hu₁, hv₁⟩ := ih₁ h₃
        obtain ⟨w₂, hu₂, hv₂⟩ := ih₂ h₄
        exact ⟨instantiate w₁ w₂,
          parInst hu₁ hu₂,
          .beta hv₁ hv₂⟩
    | beta h₃ h₄ =>
      obtain ⟨w₁, hu₁, hv₁⟩ := ih₁ h₃
      obtain ⟨w₂, hu₂, hv₂⟩ := ih₂ h₄
      exact ⟨instantiate w₁ w₂,
        parInst hu₁ hu₂,
        parInst hv₁ hv₂⟩

inductive Star : Ty → Ty → Prop where
  | refl : Star a a
  | tail : Star a b → Par b c → Star a c

theorem starTrans {a b c : Ty} (h₁ : Star a b) (h₂ : Star b c) : Star a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

theorem strip {a b c : Ty} (hd : ∀ {x y z : Ty}, Par x y → Par x z →
    ∃ w, Par y w ∧ Par z w) (hab : Par a b) (hac : Star a c) :
    ∃ d, Star b d ∧ Par c d := by
  induction hac with
  | refl => exact ⟨b, .refl, hab⟩
  | tail hac hcc' ih =>
    obtain ⟨d, hbd, hcd⟩ := ih
    obtain ⟨e, hde, hc'e⟩ := hd hcd hcc'
    exact ⟨e, .tail hbd hde, hc'e⟩

theorem starConfluent {a b c : Ty} (hd : ∀ {x y z : Ty}, Par x y → Par x z →
    ∃ w, Par y w ∧ Par z w) (hab : Star a b) (hac : Star a c) :
    ∃ d, Star b d ∧ Star c d := by
  induction hab generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | tail hab hbb' ih =>
    obtain ⟨d, hbd, hcd⟩ := ih hac
    obtain ⟨e, hb'e, hde⟩ := strip hd hbb' hbd
    exact ⟨e, hb'e, .tail hcd hde⟩

theorem starArrL {a b c : Ty} (h : Star a b) : Star (.arr a c) (.arr b c) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.arr step (parRefl _))

theorem starArrR {a b c : Ty} (h : Star a b) : Star (.arr c a) (.arr c b) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.arr (parRefl _) step)

theorem starArr {a b c d : Ty} (h₁ : Star a c) (h₂ : Star b d) :
    Star (.arr a b) (.arr c d) :=
  starTrans (starArrL h₁) (starArrR h₂)

theorem starAll {k : Kind} {a b : Ty} (h : Star a b) :
    Star (.all k a) (.all k b) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.all step)

theorem starAbs {k : Kind} {a b : Ty} (h : Star a b) :
    Star (.abs k a) (.abs k b) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.abs step)

theorem starAppL {a b c : Ty} (h : Star a b) :
    Star (.app a c) (.app b c) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.app step (parRefl _))

theorem starAppR {a b c : Ty} (h : Star a b) :
    Star (.app c a) (.app c b) := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact .tail ih (.app (parRefl _) step)

theorem starApp {a b c d : Ty} (h₁ : Star a c) (h₂ : Star b d) :
    Star (.app a b) (.app c d) :=
  starTrans (starAppL h₁) (starAppR h₂)

theorem convJoin {a b : Ty} (h : Conv a b) :
    ∃ w, Star a w ∧ Star b w := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | sym h ih =>
    obtain ⟨w, ha, hb⟩ := ih
    exact ⟨w, hb, ha⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨w₁, ha, hb₁⟩ := ih₁
    obtain ⟨w₂, hb₂, hc⟩ := ih₂
    obtain ⟨w, h₁w, h₂w⟩ := starConfluent parDiamond hb₁ hb₂
    exact ⟨w, starTrans ha h₁w, starTrans hc h₂w⟩
  | beta => exact ⟨_, .tail .refl (.beta (parRefl _) (parRefl _)), .refl⟩
  | arr _ _ ih₁ ih₂ =>
    obtain ⟨w₁, ha, hc⟩ := ih₁
    obtain ⟨w₂, hb, hd⟩ := ih₂
    exact ⟨.arr w₁ w₂, starArr ha hb, starArr hc hd⟩
  | all _ ih =>
    obtain ⟨w, ha, hb⟩ := ih
    exact ⟨.all _ w, starAll ha, starAll hb⟩
  | abs _ ih =>
    obtain ⟨w, ha, hb⟩ := ih
    exact ⟨.abs _ w, starAbs ha, starAbs hb⟩
  | app _ _ ih₁ ih₂ =>
    obtain ⟨w₁, ha, hc⟩ := ih₁
    obtain ⟨w₂, hb, hd⟩ := ih₂
    exact ⟨.app w₁ w₂, starApp ha hb, starApp hc hd⟩

theorem parToConv {a b : Ty} (h : Par a b) : Conv a b := by
  induction h with
  | var => exact .refl
  | arr _ _ ih₁ ih₂ => exact .arr ih₁ ih₂
  | all _ ih => exact .all ih
  | abs _ ih => exact .abs ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | beta _ _ ih₁ ih₂ => exact .trans (.app (.abs ih₁) ih₂) .beta

theorem starToConv {a b : Ty} (h : Star a b) : Conv a b := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .trans ih (parToConv step)

end FrontierResearch.Lowering.ConversionCore
