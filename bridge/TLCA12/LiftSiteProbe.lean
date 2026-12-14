import TLCA12.LiftSiteGraph

/-! The source commuting law is quantified over *all* proper types.
A locally bound neutral head tests an image of any kind. No eta law
is needed, even when the image itself has function kind. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme

variable {K : List Kind} {j : Kind}

/-- Inverting application to a fixed constructor variable uses confluence. -/
private theorem shape {x : KVar K (.arr j .star)} {u : Con K j} {w : Con K .star}
    (h : Con.Steps (.ap (.var x) u) w) :
    ∃ v, w = .ap (.var x) v ∧ Con.Steps u v := by
  induction h with
  | refl => exact ⟨_,rfl,.refl⟩
  | tail _ p ih =>
    obtain ⟨v,rfl,hv⟩ := ih
    cases p with
    | ap f a =>
      cases f
      exact ⟨_,rfl,hv.tail a⟩

private theorem inject {x : KVar K (.arr j .star)} {u v : Con K j}
    (h : (Con.ap (.var x) u).Conv (.ap (.var x) v)) : u.Conv v := by
  obtain ⟨_,p,q⟩ := h.join
  obtain ⟨a,rfl,pa⟩ := shape p
  obtain ⟨b,e,qb⟩ := shape q
  cases e
  exact pa.conv.trans qb.conv.symm

theorem probe {s t : KSub K K}
    (equal : ∀ T : Con K .star, (T.sub s).Conv (T.sub t))
    (x : KVar K j) : (s x).Conv (t x) := by
  let i : Kind := .arr j .star
  have e := (equal (.all i (.ap (.var .top) (.var (.old x))))).all_inj
  have h : ((s x).ren (KRen.wk (j := i))).Conv ((t x).ren KRen.wk) :=
    inject (x := .top) e
  simpa only [Mismatch.Selector.cancel] using h.sub (KSub.first (Con.dummy K i))

theorem images {X : Type} {D : Alphabet X} {i : Nat} (S : Action D i K)
    {u v : List X} (same : Same D u v) (x : KVar K j) :
    (S.seq u x).Conv (S.seq v x) := by
  apply probe
  intro T
  rw [S.seq_eq,S.seq_eq]
  exact S.congr same T

end TLCA12.Offset.LiftSite
