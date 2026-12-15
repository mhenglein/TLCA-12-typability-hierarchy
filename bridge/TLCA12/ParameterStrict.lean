import TLCA12.ParameterExt

/-! The auxiliary equalities entail ordinary beta-only solutions
with the same context and order, after moving to long syntax. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

variable {X : Type} {ps : Pairs X}

def expand (s : KSub V W) : KSub V W := fun ⦃_⦄ x => long (s x)

theorem expand_ok {s : KSub V W} (h : KSub.Fits r s) : KSub.Fits r (expand s) :=
  fun ⦃_⦄ x k => long_ok (h x k)

theorem long_read (f : X → Ty V) (a : Form X) :
    a.read (fun x => long (f x)) = long (a.read f) := by
  induction a with
  | hole => rfl
  | arr a b p q => rw [Form.read,Form.read,long,p,q]

theorem strict_commutes {s t : KSub K K}
    (h : ∀ ⦃j⦄ (x : KVar K j), Ext ((s x).sub t) ((t x).sub s)) :
    Commute (expand s) (expand t) := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro j x
  exact (long_sub _ t).trans ((Con.Conv.trans (h x)) (long_sub _ s).symm)

theorem strict_solution {f : X → Ty K} {s t : KSub K K} (lo : Bounded r K)
    (ok : ∀ x, (f x).Fits r) (hs : KSub.Fits r s) (ht : KSub.Fits r t)
    (h : ∀ ⦃j⦄ (x : KVar K j), Ext ((s x).sub t) ((t x).sub s))
    (u : ∀ a b, (a,b) ∈ ps → Ext ((a.read f).sub s) ((b.read f).sub t)) :
    Equations ps r K := by
  refine ⟨fun x => long (f x),expand s,expand t,lo,fun x => long_ok (ok x),
    expand_ok hs,expand_ok ht,strict_commutes h,?_⟩
  intro a b e
  rw [Pairs.Holds,long_read,long_read]
  exact (long_sub _ s).trans ((Con.Conv.trans (u a b e)) (long_sub _ t).symm)

theorem singleton_solution {f : X → Ty [i]} {s t : Con [i] i} (lo : i.order ≤ r)
    (ok : ∀ x, (f x).Fits r) (hs : s.Fits r) (ht : t.Fits r)
    (h : Ext (s.sub (only t)) (t.sub (only s)))
    (u : ∀ a b, (a,b) ∈ ps →
      Ext ((a.read f).sub (only s)) ((b.read f).sub (only t))) :
    Equations ps r [i] := by
  apply strict_solution (s := only s) (t := only t) _ ok (only_ok hs) (only_ok ht) _ u
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact lo
  · intro j x
    cases x with
    | top => exact h
    | old y => cases y

theorem action_equal {s t : KSub [i] [i]} (h : Commute s t) :
    ((s .top).sub t).Conv ((t .top).sub s) := by
  apply LiftSite.probe (s := fun ⦃_⦄ x => (s x).sub t) (t := fun ⦃_⦄ x => (t x).sub s)
  intro A
  simpa only [Con.sub_sub] using h A

end TLCA12.Offset.Pattern.Parameter.Arity
