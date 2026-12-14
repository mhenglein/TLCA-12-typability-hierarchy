import TLCA12.SpectrumTest

/-! Stop applying identical arguments at the first kind where direct
projection fits. In particular, a lower-order functional result is
selected without eta expansion. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse LiftSite

variable {V W : List Kind} {r : Nat} {j k : Kind} {C : Type} {cs : List C}

inductive Stop (r : Nat) : Kind → Kind → Type
  | done (j : Kind) (h : j.order ≤ r) : Stop r j j
  | step {i j k : Kind} (h : ¬ (Kind.arr i j).order ≤ r) (p : Stop r j k) :
      Stop r (.arr i j) k

def find (r : Nat) : (j : Kind) → Σ k, Stop r j k
  | .star => ⟨.star,.done _ (Nat.zero_le _)⟩
  | .arr i j =>
    if h : (Kind.arr i j).order ≤ r then ⟨_,.done _ h⟩
    else ⟨_,.step h (find r j).2⟩

namespace Stop

theorem bound (p : Stop r j k) : k.order ≤ r := by
  induction p with
  | done _ h => exact h
  | step _ _ ih => exact ih

def blend (cs : List C) : {j k : Kind} → Stop r j k → {V : List Kind} →
    Con V (Choice.arity k cs) → (C → Con V j) → Con V j
  | _, _, .done _ _, _, q, f => Choice.feed cs q f
  | _, _, .step _ p, _, q, f =>
    .lam (blend cs p (q.ren KRen.wk) (fun c => ((f c).ren KRen.wk).ap (.var .top)))

theorem fit (p : Stop r j k) {q : Con V (Choice.arity k cs)} {f : C → Con V j}
    (hq : q.Fits (r+1)) (hf : ∀ c, (f c).Fits (r+1)) (hj : j.order ≤ r+1) :
    (blend cs p q f).Fits (r+1) := by
  induction p generalizing V with
  | done => exact Choice.feedFits hq hf
  | @step i j k _ p ih =>
    have hi : i.order ≤ r+1 := by simp only [Kind.order] at hj; omega
    have hj' : j.order ≤ r+1 := by simp only [Kind.order] at hj; omega
    exact ⟨hj,ih (hq.ren _) (fun c => ⟨(hf c).ren _,hi⟩) hj'⟩

theorem sub (p : Stop r j k) (q : Con V (Choice.arity k cs)) (f : C → Con V j)
    (s : KSub V W) :
    (blend cs p q f).sub s = blend cs p (q.sub s) (fun c => (f c).sub s) := by
  induction p generalizing V W with
  | done => exact Choice.feedSub _ _ _
  | step _ p ih => simp only [blend,Con.sub,ih,Con.sub_wk,KSub.lift]

theorem dummySub (s : KSub V W) : (Con.dummy V k).sub s = Con.dummy W k := by
  induction k generalizing V W with
  | star => rfl
  | arr _ _ _ ih => exact congrArg Con.lam (ih (s.lift _))

theorem projSub [DecidableEq C] (c : C) (s : KSub V W) :
    (Choice.projection k cs c V).sub s = Choice.projection k cs c W := by
  rw [Choice.projection,Choice.projection,Choice.chooseSub,dummySub]

theorem select [DecidableEq C] (p : Stop r j k) {c : C} (hc : c ∈ cs) (f : C → Con V j) :
    Test r j (blend cs p (Choice.projection k cs c V) f) (f c) := by
  induction p generalizing V with
  | done j _ =>
    let id : KRen V V := fun ⦃_⦄ x => x
    have h := Choice.select hc f V id
    rw [Con.ren_eq_sub, show id.toSub = KSub.identity from rfl,Con.sub_id] at h
    exact fromConv h
  | @step i j k h p ih =>
    rw [high h]
    intro W s x
    rw [sub,projSub]
    refine chain (fromConv (.beta _ _)) ?_
    unfold Con.openAt
    rw [sub]
    simp only [Con.sub,Mismatch.Selector.cancel,KSub.first]
    exact ih (fun z => ((f z).sub s).ap x)

end Stop
end TLCA12.Offset.Spectrum
