import TLCA12.ParameterPositive

/-! A single change of context preserves and reflects all proper
comparisons between images. Commutation holds on unrestricted target types. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

namespace Table
variable (D : Table K n) {s t : KSub K K}

theorem square (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) (e : Commute s t) :
    ∀ ⦃i⦄ (x : KVar (ctx n) i), ((D.send s x).sub (D.send t)).Conv
      ((D.send t x).sub (D.send s)) := by
  have c := (D.commute_iff u v).mpr (fun A _ => e A)
  intro i
  apply LiftSite.probe (s := fun ⦃_⦄ z => (D.send s z).sub (D.send t))
    (t := fun ⦃_⦄ z => (D.send t z).sub (D.send s))
  intro A
  simpa only [Con.sub_sub] using c A

theorem commutes (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) (e : Commute s t) :
    Commute (D.send s) (D.send t) := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  exact Con.sub_congr _ (D.square u v e)

theorem compare {A B : Ty K} (o : A.Fits 2) (p : B.Fits 2)
    (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) :
    ((A.sub D.encode).sub (D.send s)).Conv ((B.sub D.encode).sub (D.send t)) ↔
      (A.sub s).Conv (B.sub t) := by
  have a : ((A.sub D.encode).sub (D.send s)).Conv ((A.sub s).sub D.encode) := D.simulate _ o
  have b : ((B.sub D.encode).sub (D.send t)).Conv ((B.sub t).sub D.encode) := D.simulate _ p
  rw [← D.reflect (o.sub u) (p.sub v)]
  exact ⟨fun h => a.symm.trans (h.trans b),fun h => a.trans (h.trans b.symm)⟩

theorem pattern {X : Type} (a b : Form X) {f : X → Ty K} (o : ∀ x, (f x).Fits 2)
    (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) :
    Pairs.Holds (fun i => (f i).sub D.encode) (D.send s) (D.send t) a b ↔
      Pairs.Holds f s t a b := by
  rw [Pairs.Holds,Pairs.Holds,read_sub,read_sub]
  exact D.compare (Form.read.ok o a) (Form.read.ok o b) u v

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
