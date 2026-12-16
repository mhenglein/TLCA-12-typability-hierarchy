import TLCA12.ParameterSimultaneous

/-! The translated identity acts as a unit on translated actions.
At positive target arity it still differs from the ambient identity. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

def Identical (s t : KSub K K) :=
  ∀ A : Ty K, (A.sub s).Conv (A.sub t)

def product (s t : KSub K K) : KSub K K :=
  fun ⦃_⦄ x => (s x).sub t

theorem product_ok {s t : KSub K K} (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) :
    KSub.Fits 2 (product s t) :=
  fun ⦃_⦄ x l => (u x l).sub v

theorem single (s : KSub K K) : composed [s] = s := by
  funext i x
  exact Con.sub_id (s x)

theorem double (s t : KSub K K) : composed [s,t] = product s t := by
  change (fun ⦃_⦄ x => (s x).sub (composed [t])) = _
  rw [single]
  rfl

namespace Table
variable (D : Table K n) {s t : KSub K K}

theorem faithful (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) :
    Identical (D.send s) (D.send t) ↔ Observe 2 s t := by
  have e := D.positive_iff (s := s) (t := t) (u := []) (v := []) ⟨u,trivial⟩ ⟨v,trivial⟩
  simpa only [Identical,sends,List.map_cons,List.map_nil,single] using e

theorem multiply (u : KSub.Fits 2 s) (v : KSub.Fits 2 t) :
    Identical (product (D.send s) (D.send t)) (D.send (product s t)) := by
  have e := D.positive_iff (s := s) (t := product s t) (u := [t]) (v := [])
    ⟨u,v,trivial⟩ ⟨product_ok u v,trivial⟩
  simp only [sends,List.map_cons,List.map_nil,double,single] at e
  exact e.mpr (fun _ _ => .refl _)

theorem unit (u : KSub.Fits 2 s) :
    Identical (product (D.send KSub.identity) (D.send s)) (D.send s) ∧
    Identical (product (D.send s) (D.send KSub.identity)) (D.send s) := by
  have v : KSub.Fits 2 (KSub.identity (V := K)) := fun ⦃_⦄ _ h => h
  have h : product s KSub.identity = s := by
    funext j x
    exact Con.sub_id _
  have e := D.multiply u v
  rw [h] at e
  exact ⟨D.multiply v u,e⟩

theorem nonempty (D : Table K (n+1)) (s : KSub K K) (w : Actions K) :
    ¬ Identical (D.sends (s::w)) KSub.identity := by
  intro h
  have e := LiftSite.probe h (.top (V := []) (k := Reg (n+1)))
  change ((sat (n+1) (D.tree.write (D.fill s))).sub (D.sends w)).Conv (reg (n+1)) at e
  rw [sat_sub] at e
  exact Rigid.no_lam (.var .top) _ e

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
