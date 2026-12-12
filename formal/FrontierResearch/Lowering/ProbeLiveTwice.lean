import FrontierResearch.Lowering.ProbeLiveFamily
import FrontierResearch.Lowering.ProbeTwoSlots

/-! A closed subject has a sharp width test when its receiver is
prescribed by the result. Changing that result removes the test. -/
namespace FrontierResearch.Lowering.ProbeLiveTwice

open Problem5 Problem5.Omega ArrowPrefixes ProbeLiveFamily ProbeLiveSupport
open OpenObservations UniformArrowOperand

abbrev U := Rigid.unitTy
def returns (c : Ty) : Ty := .all .star (.arr (.var 0) c)
def twice : Term := .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
def receiver (a b : Ty) := Ty.arr a (.arr b U)
def result (a b : Ty) := Ty.arr (receiver a b) U

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

theorem unequal (hc : F1.HasKind [] c .star) : Unequal .output (returns c) :=
  ⟨[.star],.var 0,c,fun _ => True,.refl,closed hc,live 0⟩

/-- The shared variable cannot offer both the identity type and
an arbitrary closed constant-result scheme, even with Fω lookups. -/
theorem conflict (hk : F1.FirstKind k) (hp : Has [k] p) (kp : HasKind [] p .star)
    (hc : F1.HasKind [] c .star) (u : HasType [] [p] (.var 0) U)
    (v : HasType [] [p] (.var 0) (returns c)) : False := by
  have kt : F1.HasKind [] (returns c) .star := .all (.arr (.var rfl) (Shared.closed_kind hc))
  obtain ⟨a,ka,_,all⟩ := force hk kp hp kt (unequal hc) v
  obtain ⟨_,_,b,cv,fix⟩ := unpack (all rfl u)
  have eq := (parts (r := [.star]) (a := .var 0) (b := .var 0) cv).2.2
  exact live 0 ((closed ka).conv (eq.trans fix).sym)

/-- Each occurrence must read the declaration introduced at the
first lambda. Closing the receiver by a second lambda does not alter
the requirement when its domain is still fixed by the result. -/
theorem requests (src : HasType [] [] twice (.arr p (result a b))) :
    HasType [] [p] (.var 0) a ∧ HasType [] [p] (.var 0) b := by
  have kp := LocalTrace.left (LocalKinding.proper src)
  have kr := LocalTrace.right (LocalKinding.proper src)
  have kh := LocalTrace.left kr
  have outer := IdentityLookup.body_at_arrow src (by simp) kp kr
  have wf : ∀ t ∈ [p], HasKind [] t .star := by simpa using kp
  have body := IdentityLookup.body_at_arrow outer wf kh (LocalTrace.right kr)
  obtain ⟨_,_,left,second⟩ := ApplicationResultRead.operands body
  obtain ⟨_,_,head,first,read⟩ := ApplicationResultRead.at_arrow.mp left
  let g := [receiver a b,p]
  have lookup := (SharedLookup.slot_iff kh (i := 0) (g := g) rfl).mp head
  obtain ⟨dom,cod⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup lookup)
  have tail := HasType.conv (HasType.var (i := 0) (g := [.arr b U]) rfl
    (LocalTrace.right kh)) cod (LocalTrace.right (LocalKinding.proper head))
  have step := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) tail
  have dom' := (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup step)).1
  exact ⟨(SharedLookup.slot_iff kp (i := 1) (g := g) rfl).mp
      (.conv first dom.sym (LocalTrace.left kh)),
    (SharedLookup.slot_iff kp (i := 1) (g := g) rfl).mp
      (.conv second dom'.sym (LocalTrace.left (LocalTrace.right kh)))⟩

private theorem inSlot (h : F1.HasType [] [p] (.var 0) t) :
    F1.HasType [] [a,p] (.var 1) t := by
  exact SubjectPreservation.typing_rename h (fun _ => 1) (by
    intro i t slot
    cases i with
    | zero => exact slot
    | succ => simp at slot)

theorem realize (kp : F1.HasKind [] p .star) (l : F1.HasType [] [p] (.var 0) a)
    (r : F1.HasType [] [p] (.var 0) b) :
    F1.HasType [] [] twice (.arr p (result a b)) := by
  have kh := F1.HasKind.arr (F1.Boundary.typing_is_proper l)
    (.arr (F1.Boundary.typing_is_proper r) ku)
  exact .lam kp (.lam kh (.app (.app (.var rfl kh) (inSlot l)) (inSlot r)))

/-- The quantified outer copy may be live in p. Specialize it only
after receiving the putative typing. The fixed receiver stays closed. -/
theorem impossible (hk : F1.FirstKind k) (hc : F1.HasKind [] c .star)
    (hp : Has [k] p)
    (src : HasType [] [] twice (.all k (.arr p (result U (returns c))))) : False := by
  have openTy := HasType.inst src (SpliceOmega.filler_kind [] k)
  let s := FiniteClients.oneSub (SpliceOmega.filler k)
  have kr : F1.HasKind [] (result U (returns c)) .star :=
    .arr (.arr ku (.arr (.all (.arr (.var rfl) (Shared.closed_kind hc))) ku)) ku
  change HasType [] [] twice (.arr (p.subst s) ((result U (returns c)).subst s)) at openTy
  rw [Shared.closed_sub kr] at openTy
  obtain ⟨l,r⟩ := requests openTy
  exact conflict hk (hp.sub s) (LocalTrace.left (LocalKinding.proper openTy)) hc l r

/-- A paired witness at any first-order list of length two or more,
still exposing exactly the specified receiver after the outer prefix. -/
theorem wide (fr : F1.FirstContext r) (len : 2 ≤ r.length)
    (ka : F1.HasKind [] a .star) (kb : F1.HasKind [] b .star)
    (ha : CallDichotomy.Ends a) (hb : CallDichotomy.Ends b) :
    ∃ p, Has r p ∧ F1.HasType [] [] twice (quantify r (.arr p (result a b))) := by
  obtain ⟨q,kq,hq,all⟩ := ProbeWide.universal fr len
  obtain ⟨_,_,_,cv,_⟩ := unpack ha
  obtain ⟨_,_,_,cv',_⟩ := unpack hb
  have l := ProbeWide.lookup kq all ka ⟨_,_,cv⟩
  have u := ProbeWide.lookup kq all kb ⟨_,_,cv'⟩
  have bare := realize kq l u
  have added := VacuousPrefix.add r fr bare
  have kt := F1.Boundary.typing_is_proper bare
  rw [VacuousPrefix.wrap,BinderMaps.shift_eq,← ConversionNormal.substVarRename,
    Shared.closed_sub kt] at added
  exact ⟨q,hq,added⟩

/-- An empty prefix suffices when the term chooses the receiver. -/
theorem free : ProbePadding.Fits [] [] [] twice := by
  let p := Ty.arr U U
  have kp : F1.HasKind [] p .star := .arr ku ku
  have h := realize kp (.var rfl kp) (.var rfl kp)
  exact ⟨_,h,p,_,.refl,U,U,.refl⟩

/-- The receiver varies with the result, not with the term. -/
theorem changed : ProbePadding.Fits [.star] [] [] twice :=
  ProbePadding.pad (m := .lam (.app (.app (.var 0) (.var 1)) (.var 1)))
    (l := []) (u := [.star]) (by simp [SubjectPreservation.WellFormed])
    free trivial ⟨inferInstance,trivial⟩

end FrontierResearch.Lowering.ProbeLiveTwice
