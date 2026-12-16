import TLCA12.ParameterInstances

/-! A fresh functional variable can observe a low-order result. This
is the neutral-head inversion of LiftSiteProbe with the observer order checked. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {s t : KSub V W}

theorem head_shape {x : KVar K (.arr j .star)} {u : Con K j} {w : Ty K}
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

theorem head_inj {x : KVar K (.arr j .star)} {u v : Con K j}
    (h : (Con.ap (.var x) u).Conv (.ap (.var x) v)) : u.Conv v := by
  obtain ⟨_,p,q⟩ := h.join
  obtain ⟨a,rfl,pa⟩ := head_shape p
  obtain ⟨b,e,qb⟩ := head_shape q
  cases e
  exact pa.conv.trans qb.conv.symm

theorem Observe.lift (e : Observe r s t) (l : i.order ≤ r) :
    Observe r (s.lift i) (t.lift i) := by
  intro A o
  exact (e (.all i A) ⟨l,o⟩).all_inj

theorem Observe.low (e : Observe r s t) {a : Con V k} (o : a.Fits r)
    (l : k.order < r) : (a.sub s).Conv (a.sub t) := by
  let i := Kind.arr k .star
  have v : i.order ≤ r := Nat.max_le.mpr ⟨l,Nat.zero_le _⟩
  have u := e.lift v (.ap (.var .top) (a.ren KRen.wk)) ⟨v,o.ren _⟩
  simp only [Con.sub,Con.sub_wk,KSub.lift] at u
  have h : ((a.sub s).ren (KRen.wk (j := i))).Conv ((a.sub t).ren KRen.wk) :=
    head_inj (x := .top) u
  simpa only [cancel] using h.sub (KSub.first (blank W i))

end TLCA12.Offset.Pattern.Parameter.Sight
