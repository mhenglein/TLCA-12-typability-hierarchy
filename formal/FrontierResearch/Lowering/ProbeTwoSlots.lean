import FrontierResearch.Lowering.ProbeWidth
import FrontierResearch.Lowering.ProbeWide

/-! A fixed consumer tests the minimum number of first-order binders
at a lambda argument. Its raw syntax also works with one order-two
binder, where the two projections can be given different answers. -/
namespace FrontierResearch.Lowering.ProbeTwoSlots
open Problem5 Problem5.Omega ArrowPrefixes UniformArrowOperand ProbePadding

/-- V = λy.k y, where k is the sole free variable. -/
def value : Term := .lam (.app (.var 1) (.var 0))
def consumer : Ty := .arr scheme Rigid.unitTy

private theorem ks : F1.HasKind d scheme .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

private theorem kc : F1.HasKind d consumer .star :=
  .arr ks (.all (.arr (.var rfl) (.var rfl)))

private theorem wf : SubjectPreservation.WellFormed [] [consumer] := by
  simpa [SubjectPreservation.WellFormed] using (kc (d := []))

/-- The same declaration that the application of k reads at S
is forced to begin with exactly the one binder supplied by the input. -/
theorem one_impossible (hk : F1.FirstKind k)
    (typed : HasType [] [consumer] value t) (shape : Pair [k] t t) : False := by
  obtain ⟨a,b,cv,inside⟩ := shape
  obtain ⟨u,v,kind,eq⟩ := ProbeWidth.expose (LocalKinding.proper typed)
    (show Has [k] t from ⟨a,b,cv⟩)
  have hu := inside.conv (ArrowPrefixes.parts (cv.sym.trans eq)).2.1
  have full : HasType [] [consumer] value (.all k (.arr u v)) := .conv typed eq kind
  have opened := HasType.inst full (SpliceOmega.filler_kind [] k)
  let p := u.subst (FiniteClients.oneSub (SpliceOmega.filler k))
  have kp : HasKind [] p .star := LocalTrace.left (LocalKinding.proper opened)
  have body := IdentityLookup.body_at_arrow opened
    (fun t m => F1.Embedding.hasKind_embed (wf t m)) kp (LocalTrace.right (LocalKinding.proper opened))
  have hp : Has [k] p := hu.sub _
  obtain ⟨_,_,fn,arg⟩ := ApplicationResultRead.operands body
  have head := (SharedLookup.slot_iff (F1.Embedding.hasKind_embed kc)
    (i := 1) (g := [p,consumer]) rfl).mp fn
  have input := (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup head)).1
  have bare := (SharedLookup.slot_iff kp (i := 0) (g := [p,consumer]) rfl).mp arg
  exact ProbeWidth.no_universal hk kp hp (.conv bare input.sym (F1.Embedding.hasKind_embed ks))

private theorem base : Fits [.star,.star] [] [consumer] value := by
  have h : F1.HasType [] [consumer] value (.arr scheme Rigid.unitTy) :=
    .lam ks (.app (.var rfl kc) (.var rfl ks))
  have both := VacuousPrefix.add [.star,.star] ⟨inferInstance,inferInstance,trivial⟩ h
  exact ⟨_,both,scheme,Rigid.unitTy,.refl,.var 1,.var 0,.refl⟩

theorem fits_iff : Fits r [] [consumer] value ↔ F1.FirstContext r ∧ 2 ≤ r.length := by
  constructor
  · intro fit
    refine ⟨fit.first,?_⟩
    cases r with
    | nil =>
      obtain ⟨_,typed,shape⟩ := pad (l := []) (u := [.star]) (m := .app (.var 1) (.var 0))
        wf fit trivial ⟨inferInstance,trivial⟩
      exact (one_impossible (k := .star) inferInstance (F1.Embedding.hasType_embed typed) shape).elim
    | cons k rest =>
      cases rest with
      | nil =>
        have hk := fit.first.1
        obtain ⟨_,typed,shape⟩ := fit
        exact (one_impossible hk (F1.Embedding.hasType_embed typed) shape).elim
      | cons => simp
  · rintro ⟨fr,wide⟩
    exact ProbeWide.retype (m := .app (.var 1) (.var 0)) wf base fr wide

private abbrev bin := Kind.arr .star (.arr .star .star)
def high := Kind.arr bin .star
private abbrev fst := Ty.abs .star (.abs .star (.var 1))
private abbrev snd := Ty.abs .star (.abs .star (.var 0))
private abbrev packed :=
  Ty.all high (.arr (.app (.var 0) fst) (.app (.var 0) snd))
private abbrev choose := Ty.abs bin (.app (.app (.var 0) (.var 2)) (.var 1))

private theorem packed_kind : HasKind d packed .star :=
  .all (.arr (.app (.var rfl) (.abs (.abs (.var rfl))))
    (.app (.var rfl) (.abs (.abs (.var rfl)))))

/-- Specialize H at λf.f A B below the two fresh proper variables.
The same H returns A on the first projection and B on the second. -/
theorem higher : ¬ F1.FirstKind high ∧
    ∃ t, HasType [] [consumer] value t ∧ Pair [high] t t := by
  have kp : HasKind [high] packed .star := packed_kind
  have y : HasType [.star,.star,high] [packed,consumer] (.var 0) packed := .var rfl packed_kind
  have kh : HasKind [.star,.star,high] choose high :=
    .abs (.app (.app (.var rfl) (.var rfl)) (.var rfl))
  have left : Conv (.app choose fst) (.var 1) :=
    (Conv.beta).trans ((Conv.app .beta .refl).trans .beta)
  have right : Conv (.app choose snd) (.var 0) :=
    (Conv.beta).trans ((Conv.app .beta .refl).trans .beta)
  have use : HasType [high] [packed,consumer] (.var 0) scheme :=
    .gen (.gen (.conv (.inst y kh) (.arr left right) (.arr (.var rfl) (.var rfl))))
  have body : HasType [high] [consumer] value (.arr packed Rigid.unitTy) :=
    .lam kp (.app (.var rfl (F1.Embedding.hasKind_embed kc)) use)
  refine ⟨fun h => ?_,.all high (.arr packed Rigid.unitTy),.gen body,
    packed,Rigid.unitTy,.refl,_,_,.refl⟩
  cases h.ok

/-- Two binders are the sharp uniform bound across all literal lambda
arguments. Apply the proposed transformation to the concrete base case. -/
theorem flexible_iff :
    ProbeMixed.Flexible ProbeWide.literal r ↔ F1.FirstContext r ∧ 2 ≤ r.length := by
  constructor
  · intro flex
    obtain ⟨_,h,input⟩ := base
    obtain ⟨_,_,shape,change⟩ := flex (v := value) rfl (F1.Boundary.typing_is_proper h) input
    exact fits_iff.mp ⟨_,change wf h,shape⟩
  · rintro ⟨fr,wide⟩
    exact ProbeWide.flexible fr wide

/-- A genuine application with z and k in distinct free slots. -/
theorem application (fr : F1.FirstContext r) (wide : 2 ≤ r.length)
    (kt : F1.HasKind [] t .star) :
    ∃ a, Pair r a t ∧
      F1.HasType [] [FreeHeadLowering.bottom,consumer] DomainProbe.subject (.arr a t) ∧
      F1.HasType [] [FreeHeadLowering.bottom,consumer] (Subject.rename Nat.succ value) a ∧
      F1.HasType [] [FreeHeadLowering.bottom,consumer]
        (.app DomainProbe.subject (Subject.rename Nat.succ value)) t := by
  obtain ⟨a,arg,pair⟩ := fits_iff.mpr ⟨fr,wide⟩
  have input : Pair r a t := pair
  have req := ProbeReflection.extract (.arr (F1.Boundary.typing_is_proper arg) kt)
    (CallDichotomy.Form.arrow (law := Pair r) input .refl)
  have raised := SubjectPreservation.typing_rename (ProbeRealization.of_request req)
    id (g' := [FreeHeadLowering.bottom,consumer]) (by
      intro i b pos
      cases i with
      | zero => exact pos
      | succ => simp at pos)
  rw [Subject.rename_id] at raised
  have v := SubjectPreservation.typing_weaken_head arg FreeHeadLowering.bottom
  exact ⟨a,input,raised,v,.app raised v⟩

end FrontierResearch.Lowering.ProbeTwoSlots
