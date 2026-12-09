import FrontierResearch.Lowering.TransportFamilyUses

/-! A single polymorphic term function may be used at two ordinary
parameters while its argument declaration is also shared.  The target keeps
the original finite carrier width for both declarations; only the eventual
high instances are projected. -/

namespace FrontierResearch
namespace Lowering
namespace GenericCarrier

open Problem5 Problem5.Omega
open ConversionCore
open FiniteClients TransportShape TransportFamily TransportFamilyUses
open LocalKinding LocalProjection
open Finite (SlotExpr)

variable {xs : List Ty} {v : Fin xs.length → Ty}

/-- `p` and `f` are each bound once.  The two occurrences of `f p` are the
same raw term; their source derivations may choose different ordinary and
higher-order instances. -/
def sharedClient : Term :=
  .lam (.lam (.lam
    (.app (.app (.var 0) (.app (.var 1) (.var 2)))
      (.app (.var 1) (.var 2)))))

private def pSource (e : SlotExpr xs) (v : Fin xs.length → Ty) : Ty :=
  .all .star (scheme v e)

private def fSource (e : SlotExpr xs) (v : Fin xs.length → Ty) : Ty :=
  .all .star (.arr (scheme v e) (scheme v e))

private def pTarget (e : SlotExpr xs) : Ty :=
  .all .star (lowScheme xs e)

private def fTarget (e : SlotExpr xs) : Ty :=
  .all .star (.arr (lowScheme xs e) (lowScheme xs e))

private theorem low_closed (e : SlotExpr xs) (s : Nat → Ty) :
    (lowScheme xs e).subst s = lowScheme xs e :=
  Shared.closed_sub (target_kind (d := []) e) s

theorem shared_two_uses
    (R : Reader) (u w : Use d .star) (e : SlotExpr xs)
    (hv : ∀ i, HasKind (.star :: d) (v i) Finite.unaryKind)
    (hc : HasKind d c .star) :
    HasType d [] sharedClient
      (.arr (pSource e v)
        (.arr (fSource e v)
          (.arr (.arr (u.out v e) (.arr (w.out v e) c)) c))) ∧
    F1.HasType (d.map LocalProjection.cut) [] sharedClient
      (.arr (pTarget e)
        (.arr (fTarget e)
          (.arr
            (.arr (translate R (u.kind hv e))
              (.arr (translate R (w.kind hv e)) (translate R hc)))
            (translate R hc)))) := by
  let actualU : Fin xs.length → Ty :=
    fun i => instantiate (v i) u.parameter
  let actualW : Fin xs.length → Ty :=
    fun i => instantiate (v i) w.parameter
  let hvU : ∀ i, HasKind d (actualU i) Finite.unaryKind :=
    fun i => kind_inst (hv i) u.parameter_kind
  let hvW : ∀ i, HasKind d (actualW i) Finite.unaryKind :=
    fun i => kind_inst (hv i) w.parameter_kind
  let ku := u.kind hv e
  let kw := w.kind hv e
  let kty := Ty.arr (u.out v e) (.arr (w.out v e) c)
  let pty := pSource e v
  let fty := fSource e v
  have hpKind : HasKind d pty .star := by
    exact .all (scheme_kind hv e)
  have hfKind : HasKind d fty .star := by
    exact .all (.arr (scheme_kind hv e) (scheme_kind hv e))
  have hkKind : HasKind d kty .star := .arr ku (.arr kw hc)
  have pVar : HasType d [kty, fty, pty] (.var 2) pty := .var rfl hpKind
  have fVar : HasType d [kty, fty, pty] (.var 1) fty := .var rfl hfKind
  have pU := HasType.inst pVar u.parameter_kind
  have fU := HasType.inst fVar u.parameter_kind
  change HasType d [kty, fty, pty] (.var 2)
    ((scheme v e).subst (oneSub u.parameter)) at pU
  change HasType d [kty, fty, pty] (.var 1)
    ((Ty.arr (scheme v e) (scheme v e)).subst (oneSub u.parameter)) at fU
  rw [scheme_sub] at pU
  simp only [Ty.subst, scheme_sub] at fU
  change HasType d [kty, fty, pty] (.var 2) (scheme actualU e) at pU
  change HasType d [kty, fty, pty] (.var 1)
    (.arr (scheme actualU e) (scheme actualU e)) at fU
  have callU : HasType d [kty, fty, pty]
      (.app (.var 1) (.var 2)) (scheme actualU e) := .app fU pU
  have outU := HasType.inst callU u.fn_kind
  change HasType d [kty, fty, pty]
      (.app (.var 1) (.var 2)) (u.out v e) at outU
  have pW := HasType.inst pVar w.parameter_kind
  have fW := HasType.inst fVar w.parameter_kind
  change HasType d [kty, fty, pty] (.var 2)
    ((scheme v e).subst (oneSub w.parameter)) at pW
  change HasType d [kty, fty, pty] (.var 1)
    ((Ty.arr (scheme v e) (scheme v e)).subst (oneSub w.parameter)) at fW
  rw [scheme_sub] at pW
  simp only [Ty.subst, scheme_sub] at fW
  change HasType d [kty, fty, pty] (.var 2) (scheme actualW e) at pW
  change HasType d [kty, fty, pty] (.var 1)
    (.arr (scheme actualW e) (scheme actualW e)) at fW
  have callW : HasType d [kty, fty, pty]
      (.app (.var 1) (.var 2)) (scheme actualW e) := .app fW pW
  have outW := HasType.inst callW w.fn_kind
  change HasType d [kty, fty, pty]
      (.app (.var 1) (.var 2)) (w.out v e) at outW
  have source : HasType d [] sharedClient
      (.arr pty (.arr fty (.arr kty c))) := by
    exact .lam hpKind (.lam hfKind (.lam hkKind
      (.app (.app (.var rfl hkKind) outU) outW)))
  let targetCtx := d.map LocalProjection.cut
  let pu := translate R u.parameter_kind
  let pw := translate R w.parameter_kind
  have hpTargetKind : F1.HasKind targetCtx (pTarget e) .star := by
    exact .all (target_kind (d := .star :: targetCtx) e)
  have hfTargetKind : F1.HasKind targetCtx (fTarget e) .star := by
    exact .all (.arr (target_kind (d := .star :: targetCtx) e)
      (target_kind (d := .star :: targetCtx) e))
  have hkTargetKind : F1.HasKind targetCtx
      (.arr (translate R (u.kind hv e))
        (.arr (translate R (w.kind hv e)) (translate R hc))) .star := by
    exact .arr (translate_kind R ku)
      (.arr (translate_kind R kw) (translate_kind R hc))
  have pVarT : F1.HasType targetCtx
      [Ty.arr (translate R (u.kind hv e))
          (.arr (translate R (w.kind hv e)) (translate R hc)),
        fTarget e, pTarget e] (.var 2) (pTarget e) :=
    .var rfl hpTargetKind
  have fVarT : F1.HasType targetCtx
      [Ty.arr (translate R (u.kind hv e))
          (.arr (translate R (w.kind hv e)) (translate R hc)),
        fTarget e, pTarget e] (.var 1) (fTarget e) :=
    .var rfl hfTargetKind
  have pUT := F1.HasType.inst pVarT (translate_kind R u.parameter_kind)
  have fUT := F1.HasType.inst fVarT (translate_kind R u.parameter_kind)
  have pEqU : instantiate (lowScheme xs e) pu = lowScheme xs e := by
    unfold instantiate
    exact low_closed e _
  have fEqU : instantiate (.arr (lowScheme xs e) (lowScheme xs e)) pu =
      .arr (lowScheme xs e) (lowScheme xs e) := by
    unfold instantiate
    simp only [Ty.subst, low_closed]
  rw [pEqU] at pUT
  rw [fEqU] at fUT
  have callUT : F1.HasType targetCtx
      [Ty.arr (translate R (u.kind hv e))
          (.arr (translate R (w.kind hv e)) (translate R hc)),
        fTarget e, pTarget e] (.app (.var 1) (.var 2))
      (lowScheme xs e) := .app fUT pUT
  have outUT := TransportFamily.eliminate R e hvU u.fn_kind callUT
  have pWT := F1.HasType.inst pVarT (translate_kind R w.parameter_kind)
  have fWT := F1.HasType.inst fVarT (translate_kind R w.parameter_kind)
  have pEqW : instantiate (lowScheme xs e) pw = lowScheme xs e := by
    unfold instantiate
    exact low_closed e _
  have fEqW : instantiate (.arr (lowScheme xs e) (lowScheme xs e)) pw =
      .arr (lowScheme xs e) (lowScheme xs e) := by
    unfold instantiate
    simp only [Ty.subst, low_closed]
  rw [pEqW] at pWT
  rw [fEqW] at fWT
  have callWT : F1.HasType targetCtx
      [Ty.arr (translate R (u.kind hv e))
          (.arr (translate R (w.kind hv e)) (translate R hc)),
        fTarget e, pTarget e] (.app (.var 1) (.var 2))
      (lowScheme xs e) := .app fWT pWT
  have outWT := TransportFamily.eliminate R e hvW w.fn_kind callWT
  have target : F1.HasType targetCtx [] sharedClient
      (.arr (pTarget e)
        (.arr (fTarget e)
          (.arr
            (.arr (translate R (u.kind hv e))
              (.arr (translate R (w.kind hv e)) (translate R hc)))
            (translate R hc)))) := by
    exact .lam hpTargetKind (.lam hfTargetKind (.lam hkTargetKind
      (.app (.app (.var rfl hkTargetKind) outUT) outWT)))
  exact ⟨source, target⟩

end GenericCarrier
end Lowering
end FrontierResearch
