import FrontierResearch.Lowering.ProbeSharing

/-! An actual lambda argument can be retyped at an extended prefix.
There is no rule for changing an arbitrary term's arrow domain. The
proof goes back to the binder and replays its original body. -/
namespace FrontierResearch.Lowering.ProbePadding
open Problem5 Problem5.Omega Subject SubjectPreservation ArrowPrefixes
open OpenObservations FiniteClients BinderMaps VacuousPrefix

/-- A possible input of N with both inner prefixes fixed at r. -/
def Fits (r e : List Kind) (g : List Ty) (v : Term) :=
  ∃ t, F1.HasType e g v t ∧ Pair r t t

private theorem generalize (r : List Kind) (fr : F1.FirstContext r)
    (kp : F1.HasKind (r ++ e) p .star) (read : F1.HasType (r ++ e) [p] (.var 0) t) :
    F1.HasType e [quantify r p] (.var 0) (quantify r t) := by
  induction r generalizing p t with
  | nil => exact read
  | cons k r ih =>
    letI : F1.FirstKind k := fr.1
    exact ih fr.2 (.all kp) (ProbeJoin.generalize kp read)

/-- Add unused variables outside the existing prefix without capture. -/
private theorem wrap_has (h : Has r t) (u : List Kind) : Has (r ++ u) (wrap u t) := by
  have fresh : Has r (renameDepth u.length t) := by
    rw [shift_eq,← ConversionNormal.substVarRename]
    exact h.sub _
  obtain ⟨a,b,cv⟩ := fresh
  exact ⟨a,b,by rw [IdentityDomainClass.quantify_append]; exact quantify_conv _ cv⟩

private theorem raised_arrow (ka : F1.HasKind e a .star) (kb : F1.HasKind e b .star)
    (l : List Kind) (fl : F1.FirstContext l) :
    F1.HasKind e (wrap l (.arr a b)) .star ∧ Has l (wrap l (.arr a b)) := by
  refine ⟨kind l fl (.arr ka kb),renameDepth l.length a,renameDepth l.length b,?_⟩
  simp only [wrap,shift_eq,Ty.rename]
  exact .refl

private theorem use_slot (kp : F1.HasKind e p .star) (use : F1.HasType e [p] (.var 0) t)
    (x : F1.HasType e g (.var 0) p) : F1.HasType e g (.var 0) t := by
  have wf : WellFormed e [p] := by simpa [WellFormed] using kp
  apply typing_subst use wf (s := fun _ => .var 0)
  intro i a slot
  cases i with
  | zero => cases slot; exact x
  | succ i => simp at slot

/-- Insert l inside the live prefix and u outside it. Look up the
old type at the resulting declaration even under its original binders. -/
theorem extend (kt : F1.HasKind e t .star) (h : Has r t)
    (fl : F1.FirstContext l) (fu : F1.FirstContext u) :
    ∃ p, F1.HasKind e p .star ∧ Has (l ++ r ++ u) p ∧ F1.HasType e [p] (.var 0) t := by
  obtain ⟨a,b,eq⟩ := h
  obtain ⟨fr,x,y,kx,ky,cx,cy⟩ := ProbeReflection.expose kt eq
  obtain ⟨kfresh,shape⟩ := raised_arrow kx ky l fl
  let base := quantify r (wrap l (.arr x y))
  have base_kind := quant_kind fr kfresh
  have base_shape : Has (l ++ r) base := by
    obtain ⟨a,b,cv⟩ := shape
    exact ⟨a,b,by rw [IdentityDomainClass.quantify_append]; exact quantify_conv _ cv⟩
  have proj : F1.HasType e [base] (.var 0) (quantify r (.arr x y)) :=
    generalize r fr kfresh (remove l fl (.arr kx ky) (.var rfl kfresh))
  have cv := (eq.trans (quantify_conv r (.arr cx cy))).sym
  have old := F1.HasType.conv proj
    (ConversionReflection.reflect_conv (quant_kind fr (.arr kx ky)) kt cv) kt
  have kp := kind u fu base_kind
  exact ⟨_,kp,wrap_has base_shape u,use_slot base_kind old
    (remove u fu base_kind (.var rfl kp))⟩

private theorem retype (wf : WellFormed e g) (h : F1.HasType e g (.lam m) (.arr a b))
    (kp : F1.HasKind e p .star) (read : F1.HasType e [p] (.var 0) a) :
    F1.HasType e g (.lam m) (.arr p b) := by
  obtain ⟨a',b',body,dom,cod⟩ := F1Abstraction.arrow_view h
  have ka := (F1.conv_wellKinded dom).2
  have old : WellFormed e (a' :: g) := by
    intro t mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ka
    · exact wf _ tail
  have sub : TypedSub e (a' :: g) (p :: g) Term.var := by
    intro i t pos
    cases i with
    | zero =>
      cases pos
      exact .conv (use_slot kp read (.var rfl kp)) dom ka
    | succ i => exact .var pos (wf _ (List.mem_of_getElem? (l := g) (i := i) pos))
  have same := (VariableSpine.subst_vars m id).trans (rename_id m)
  have typed : F1.HasType e (p :: g) m b' := same ▸ typing_subst body old sub
  exact .lam kp (.conv typed cod (F1.conv_wellKinded cod).2)

/-- A way to supply the old parameter type by lookup suffices to
replace both copies of the prefix. Choose it before seeing the body. -/
theorem change_prefix (kt : F1.HasKind e t .star) (h : Pair r t t)
    (fs : F1.FirstContext qs)
    (supply : ∀ {a}, F1.HasKind e a .star → Has r a →
      ∃ p, F1.HasKind e p .star ∧ Has qs p ∧ F1.HasType e [p] (.var 0) a) :
    ∃ w, F1.HasKind e w .star ∧ Pair qs w w ∧
      ∀ {g m}, WellFormed e g → F1.HasType e g (.lam m) t → F1.HasType e g (.lam m) w := by
  obtain ⟨a,b,cv,ha⟩ := h
  obtain ⟨fr,x,y,kx,ky,cx,cy⟩ := ProbeReflection.expose kt cv
  have eq := cv.trans (quantify_conv r (.arr cx cy))
  have k := quant_kind fr (.arr kx ky)
  have args := fillers (d := e) r fr
  have kx' := F1.Boundary.kind_subst kx (SimultaneousInputs.first_valid args)
  have ky' := F1.Boundary.kind_subst ky (SimultaneousInputs.first_valid args)
  obtain ⟨p,kp,hp,read⟩ := supply kx' ((ha.conv cx).sub _)
  have shifted : Has qs (renameDepth qs.length p) := by
    rw [shift_eq,← ConversionNormal.substVarRename]
    exact hp.sub _
  refine ⟨_,kind qs fs (.arr kp ky'),⟨_,renameDepth qs.length (y.subst (prefixSub (r.map (fun k => LookupHeads.firstConstant k Rigid.unitTy)))),?_,shifted⟩,?_⟩
  · simp only [wrap,shift_eq,Ty.rename]
    exact .refl
  · intro g m wf typed
    have full := F1.HasType.conv typed (ConversionReflection.reflect_conv kt k eq) k
    have opened := VectorFamilies.specialize_prefix_dep fr args (.arr kx ky) full
    exact add qs fs (retype wf opened kp read)

/-- Fix the extended type before we know the eventual term or
its other assumptions. This order matters for nested calls. -/
theorem transport (kt : F1.HasKind e t .star) (h : Pair r t t)
    (fl : F1.FirstContext l) (fu : F1.FirstContext u) :
    ∃ w, F1.HasKind e w .star ∧ Pair (l ++ r ++ u) w w ∧
      ∀ {g m}, WellFormed e g → F1.HasType e g (.lam m) t → F1.HasType e g (.lam m) w := by
  obtain ⟨x,y,cv,inside⟩ := h
  have fr := (ProbeReflection.expose kt cv).1
  exact change_prefix kt ⟨x,y,cv,inside⟩ (first_append (first_append fl fr) fu)
    (fun k shape => extend k shape fl fu)

theorem Fits.first (h : Fits r e g v) : F1.FirstContext r := by
  obtain ⟨t,typed,_,_,cv,_⟩ := h
  exact (ProbeReflection.expose (F1.Boundary.typing_is_proper typed) cv).1

theorem pad (wf : WellFormed e g) (h : Fits r e g (.lam m))
    (fl : F1.FirstContext l) (fu : F1.FirstContext u) :
    Fits (l ++ r ++ u) e g (.lam m) := by
  obtain ⟨t,typed,shape⟩ := h
  obtain ⟨w,_,hw,change⟩ := transport (F1.Boundary.typing_is_proper typed) shape fl fu
  exact ⟨w,change wf typed,hw⟩

end FrontierResearch.Lowering.ProbePadding
