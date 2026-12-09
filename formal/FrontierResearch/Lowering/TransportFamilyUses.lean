import FrontierResearch.Lowering.TransportFamily

/-! One chosen declaration can serve two independent ordinary parameters
and two independent higher-order constructors. The raw term binds it once. -/
namespace FrontierResearch.Lowering.TransportFamilyUses

open Problem5 Problem5.Omega FiniteClients TransportShape TransportFamily LocalKinding
open Finite (SlotExpr)

structure Use (d : List Kind) (q : Kind) where
  parameter : Ty
  parameter_kind : HasKind d parameter q
  fn : Ty
  fn_kind : HasKind d fn Finite.highKind

variable {xs : List Ty} {v : Fin xs.length → Ty}

def Use.inputs (u : Use d q) (v : Fin xs.length → Ty) := fun i => instantiate (v i) u.parameter

def Use.out (u : Use d q) (v : Fin xs.length → Ty) (e : SlotExpr xs) :=
  instantiate (body (u.inputs v) 0 e) u.fn

theorem Use.kind (u : Use d q) (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind) (e : SlotExpr xs) :
    HasKind d (u.out v e) .star :=
  kind_inst (LocalTrace.unAll (scheme_kind (fun i => kind_inst (hv i) u.parameter_kind) e)) u.fn_kind

/-- The value may itself be a computation. The two declarations at its
boundary are enough to produce both actual instance judgments. -/
theorem apply_use (R : Reader) (u : Use d q) (e : SlotExpr xs)
    (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind)
    (src : HasType d g m (.all q (scheme v e))) (dst : F1.HasType (d.map LocalProjection.cut) target m (lowScheme xs e)) :
    HasType d g m (u.out v e) ∧ F1.HasType (d.map LocalProjection.cut) target m (translate R (u.kind hv e)) := by
  let actual := fun i => kind_inst (hv i) u.parameter_kind
  let grouped := TransportBoundaryMap.relabel (column actual) e
  obtain ⟨source, targetStage⟩ := regroup e hv u.parameter_kind src dst
  have useSource := HasType.inst source u.fn_kind
  have useTarget := TransportFamily.eliminate R grouped (key_kind_at actual) u.fn_kind targetStage
  have eq := inst_congr (grouped_body e actual) (Conv.refl (a := u.fn))
  have translated := translate_conv R (u.kind hv e) (proper useSource) eq
  exact ⟨.conv useSource eq.sym (u.kind hv e), translated.symm ▸ useTarget⟩

def client : Term := .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))

/-- The user of the declaration supplies only source types and their kinds.
The resulting target proof binds p once for both polymorphic uses. -/
theorem two_uses (R : Reader) (u w : Use d q) (e : SlotExpr xs)
    (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind) (hc : HasKind d c .star) :
    HasType d [] client (.arr (.all q (scheme v e)) (.arr (.arr (u.out v e) (.arr (w.out v e) c)) c)) ∧
    F1.HasType (d.map LocalProjection.cut) [] client (.arr (lowScheme xs e)
      (.arr (.arr (translate R (u.kind hv e)) (.arr (translate R (w.kind hv e)) (translate R hc))) (translate R hc))) := by
  let decl := HasKind.all (scheme_kind hv e)
  let useK := HasKind.arr (u.kind hv e) (.arr (w.kind hv e) hc)
  let dstK := F1.HasKind.arr (translate_kind R (u.kind hv e)) (.arr (translate_kind R (w.kind hv e)) (translate_kind R hc))
  let sc := Ty.arr (u.out v e) (.arr (w.out v e) c)
  let tc := Ty.arr (translate R (u.kind hv e)) (.arr (translate R (w.kind hv e)) (translate R hc))
  have src : HasType d [sc, .all q (scheme v e)] (.var 1) (.all q (scheme v e)) := .var rfl decl
  have dst : F1.HasType (d.map LocalProjection.cut) [tc, lowScheme xs e] (.var 1) (lowScheme xs e) :=
    .var rfl (target_kind e)
  have first := apply_use R u e hv src dst
  have second := apply_use R w e hv src dst
  exact ⟨.lam decl (.lam useK (.app (.app (.var rfl useK) first.1) second.1)),
    .lam (target_kind e) (.lam dstK (.app (.app (.var rfl dstK) first.2) second.2))⟩

/-- Instantiate the ordinary parameter, pass the resulting intact high
scheme through a real function f, then instantiate f p at the chosen H.
The two typing derivations are constructed from source kinds alone. -/
theorem through_function (R : Reader) (u : Use d q) (e : SlotExpr xs)
    (hv : ∀ i, HasKind (q :: d) (v i) Finite.unaryKind) :
    let actual := fun i => kind_inst (hv i) u.parameter_kind
    let grouped := TransportBoundaryMap.relabel (column actual) e
    let s := scheme (keys actual).get grouped
    let l := lowScheme (keys actual) grouped
    let m := Term.lam (.lam (.app (.var 0) (.var 1)))
    HasType d [] m (.arr (.all q (scheme v e)) (.arr (.arr s s) (u.out v e))) ∧
      F1.HasType (d.map LocalProjection.cut) [] m (.arr (lowScheme xs e)
        (.arr (.arr l l) (translate R (u.kind hv e)))) := by
  let actual := fun i => kind_inst (hv i) u.parameter_kind
  let grouped := TransportBoundaryMap.relabel (column actual) e
  let s := scheme (keys actual).get grouped
  let l := lowScheme (keys actual) grouped
  let hs := scheme_kind (key_kind_at actual) grouped
  let hl := target_kind (d := d.map LocalProjection.cut) grouped
  let decl := Ty.all q (scheme v e)
  have hd : HasKind d decl .star := .all (scheme_kind hv e)
  have pv : HasType d [.arr s s, decl] (.var 1) decl := .var rfl hd
  have pt : F1.HasType (d.map LocalProjection.cut) [.arr l l, lowScheme xs e] (.var 1) (lowScheme xs e) :=
    .var rfl (target_kind e)
  obtain ⟨p, p'⟩ := regroup e hv u.parameter_kind pv pt
  have carried := HasType.app (.var (i := 0) rfl (.arr hs hs)) p
  have carried' := F1.HasType.app (.var (i := 0) rfl (.arr hl hl)) p'
  have used := HasType.inst carried u.fn_kind
  have used' := TransportFamily.eliminate R grouped (key_kind_at actual) u.fn_kind carried'
  have eq := inst_congr (grouped_body e actual) (Conv.refl (a := u.fn))
  have align := translate_conv R (u.kind hv e) (proper used) eq
  exact ⟨.lam hd (.lam (.arr hs hs) (.conv used eq.sym (u.kind hv e))),
    .lam (target_kind e) (.lam (.arr hl hl) (align.symm ▸ used'))⟩

end FrontierResearch.Lowering.TransportFamilyUses
