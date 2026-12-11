import FrontierResearch.Lowering.ProbeSelfInput
import FrontierResearch.Lowering.ProbeMixed

/-! Two independent slots suffice to choose an arbitrary domain and
codomain. The old prefix does not have to occur in the new one. -/
namespace FrontierResearch.Lowering.ProbeWide
open Problem5 Problem5.Omega ArrowPrefixes BinderMaps OpenObservations
open CriticalDemands DomainProbe ProbeRequests ProbeMixed

/-- A closed declaration can be used under the original leading binders. -/
private theorem close_lookup (kp : F1.HasKind [] p .star) (fs : F1.FirstContext s)
    (h : F1.HasType (s ++ d) [p] (.var 0) t) :
    F1.HasType d [p] (.var 0) (quantify s t) := by
  induction s generalizing t with
  | nil => exact h
  | cons k s ih =>
    letI : F1.FirstKind k := fs.1
    have eq : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename,Shared.closed_sub kp]
    apply ih fs.2 (t := .all k t)
    apply F1.HasType.gen
    simpa only [List.map_cons,List.map_nil,List.cons_append,eq] using h

def Universal (p : Ty) :=
  ∀ {d a b}, F1.HasKind d a .star → F1.HasKind d b .star →
    F1.HasType d [p] (.var 0) (.arr a b)

theorem lookup (kp : F1.HasKind [] p .star) (all : Universal p)
    (kt : F1.HasKind d t .star) (h : Has s t) :
    F1.HasType d [p] (.var 0) t := by
  obtain ⟨a,b,cv⟩ := h
  obtain ⟨fs,x,y,kx,ky,cx,cy⟩ := ProbeReflection.expose kt cv
  have k := quant_kind fs (.arr kx ky)
  have eq := cv.trans (quantify_conv s (.arr cx cy))
  exact .conv (close_lookup kp fs (all kx ky)) (ConversionReflection.reflect_conv k kt eq.sym) kt

def literal : Term → Bool
  | .lam _ => true
  | _ => false

theorem flexible_of (fr : F1.FirstContext r)
    (hp : ∃ p, F1.HasKind [] p .star ∧ Has r p ∧ Universal p) : Flexible literal r := by
  obtain ⟨p,kp,has,all⟩ := hp
  intro v d a s hit ka shape
  cases v with
  | lam m =>
    obtain ⟨b,kb,out,move⟩ := ProbePadding.change_prefix ka shape fr
      (fun k h => ⟨p,Shared.closed_kind kp,has,lookup kp all k h⟩)
    exact ⟨b,kb,out,fun wf typed => move wf typed⟩
  | var | app => cases hit

open ProbeSelfInput FiniteClients

private def endpoints (k l : Kind) :=
  Ty.arr (applyBottom k (.var 0)) (applyBottom l (.var 1))

private theorem two (fr : F1.FirstContext (k :: l :: rest)) :
    ∃ p, F1.HasKind [] p .star ∧ Has (k :: l :: rest) p ∧ Universal p := by
  letI : F1.FirstKind k := fr.1
  letI : F1.FirstKind l := fr.2.1
  have typed : ∀ {d}, F1.HasKind ((k :: l :: rest) ++ d) (endpoints k l) .star :=
    .arr (applyBottom_kind fr.1 (.var rfl)) (applyBottom_kind fr.2.1 (.var rfl))
  have kp := quant_kind (d := []) fr typed
  refine ⟨_,kp,⟨_,_,.refl⟩,?_⟩
  intro d a b ka kb
  have args := SimultaneousInputs.FirstArguments.cons (liveConstant_kind fr.1 ka)
    (.cons (liveConstant_kind fr.2.1 kb) (VacuousPrefix.fillers rest fr.2.2))
  have raw := VectorFamilies.specialize_prefix_dep fr args typed
    (F1.HasType.var (g := [quantify (k :: l :: rest) (endpoints k l)]) (i := 0)
      rfl (Shared.closed_kind kp))
  apply F1.HasType.conv raw _ (.arr ka kb)
  apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper raw) (.arr ka kb)
  exact .arr (slot_conversion (a := a) fr.1 rfl) (slot_conversion (a := b) fr.2.1 rfl)

/-- No relation between the old and new lists is required. -/
theorem universal (fr : F1.FirstContext r) (wide : 2 ≤ r.length) :
    ∃ p, F1.HasKind [] p .star ∧ Has r p ∧ Universal p := by
  match r with
  | k :: l :: rest => exact two fr
  | [] | [_] => simp at wide

theorem flexible (fr : F1.FirstContext r) (wide : 2 ≤ r.length) : Flexible literal r :=
  flexible_of fr (universal fr wide)

theorem retype (wf : SubjectPreservation.WellFormed d g)
    (fit : ProbePadding.Fits s d g (.lam m)) (fr : F1.FirstContext r) (wide : 2 ≤ r.length) :
    ProbePadding.Fits r d g (.lam m) := by
  obtain ⟨a,h,shape⟩ := fit
  obtain ⟨b,_,out,change⟩ := flexible fr wide (v := .lam m) rfl (F1.Boundary.typing_is_proper h) shape
  exact ⟨b,change wf h,out⟩

/-- Arbitrarily many nested calls can be present. The retained uses
alone have to agree at this prescribed list. -/
theorem restore (fd : F1.FirstContext d) (enough : 1 ≤ n)
    (read : Reads n b subject d vs t xs) (fr : F1.FirstContext r) (wide : 2 ≤ r.length)
    (agree : ∀ a ∈ kept literal 0 b xs, Request r [] a) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) subject) vs) t :=
  ProbeMixed.restore fd enough read (flexible fr wide) agree

theorem critical (bad : CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs))
    (fd : F1.FirstContext d) (enough : 1 ≤ n) (read : Reads n b subject d vs t xs)
    (one : kept literal 0 b xs = [a]) : ∃ r, Request r [] a ∧ r.length ≤ 1 := by
  obtain ⟨r,req,no⟩ := critical_one bad fd enough read one
  exact ⟨r,req,Nat.le_of_not_gt (fun wide => no (flexible (ProbeMixed.first req) wide))⟩

end FrontierResearch.Lowering.ProbeWide
