import FrontierResearch.Lowering.SaturatedCalls
import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.IdentitySchemes
import FrontierResearch.Lowering.SharedLookupExamples

/-! Two fixed input slots of the same consumer can force incompatible
declarations on a bare identity. A third occurrence also calls the supplier. -/
namespace FrontierResearch.Lowering.FixedConsumer

open Problem5 Problem5.Omega

abbrev U := Rigid.unitTy
abbrev V := Ty.arr U (.arr U U)
abbrev H := Ty.arr U (.arr V (.arr U U))

/-- h x x under the binder of x. The two outer free variables are y and h. -/
def twice : Term := .app (.app (.var 2) (.var 0)) (.var 0)

/-- h x x (x y) exercises both bare arguments and a called occurrence. -/
def mixed : Term := .app twice (.app (.var 0) (.var 1))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind d V .star := .arr ku (.arr ku ku)
private theorem kh : F1.HasKind d H .star := .arr ku (.arr kv (.arr ku ku))
private theorem idU : F1.HasType d g Term.identity U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private theorem idV : F1.HasType d g Term.identity V := .lam ku (.inst (.var rfl ku) ku)

/-- Every typing of the first two applications really asks the two slots for U and V. -/
private theorem forced (kp : HasKind [] p .star) (h : HasType [] (p :: U :: H :: []) twice t) :
    HasType [] [p] (.var 0) U ∧ HasType [] [p] (.var 0) V := by
  obtain ⟨a,b,left,second⟩ := ApplicationResultRead.operands h
  obtain ⟨s,r,head,first,read⟩ := ApplicationResultRead.at_arrow.mp left
  have lookup := (SharedLookup.slot_iff (F1.Embedding.hasKind_embed kh) (i := 2)
    (g := [p,U,H]) (by rfl)).mp head
  obtain ⟨dom,cod⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup lookup)
  have kr := LocalTrace.right (LocalKinding.proper head)
  have tailKind := F1.Embedding.hasKind_embed (d := []) (F1.HasKind.arr kv (.arr ku ku))
  have tail : HasType [] [Ty.arr V (.arr U U)] (.var 0) r :=
    .conv (.var rfl tailKind) cod kr
  have result := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) tail
  have dom2 := (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup result)).1
  exact ⟨(SharedLookup.slot_iff kp (i := 0) (g := [p,U,H]) rfl).mp
      (.conv first dom.sym (F1.Embedding.hasKind_embed ku)),
    (SharedLookup.slot_iff kp (i := 0) (g := [p,U,H]) rfl).mp
      (.conv second dom2.sym (F1.Embedding.hasKind_embed kv))⟩

/-- No declaration of the identity can supply both bare U and V. -/
theorem identity_demands_incompatible (prod : HasType [] g Term.identity p) (first : HasType [] [p] (.var 0) U)
    (second : HasType [] [p] (.var 0) V) : False := by
  have opened := QuantifiedClients.open_at (ks := [.star]) (t := .arr (.var 0) (.var 0))
    (LocalKinding.proper prod) first
  exact NormalInversion.arrow_not_all
    (IdentitySchemes.shared_endpoints prod (by rfl) opened (by rfl) second).sym

private theorem fixedWell : ∀ t ∈ [U,H], HasKind [] t .star := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact F1.Embedding.hasKind_embed ku
  · have eq : t = H := by simpa using ht
    exact eq ▸ F1.Embedding.hasKind_embed kh

private theorem reject (firstTwo : ∀ {p t}, HasType [] [p,U,H] b t →
      ∃ q, HasType [] [p,U,H] twice q) (h : HasType [] [U,H] (.app (.lam b) Term.identity) t) : False := by
  obtain ⟨p,q,op,prod⟩ := ApplicationResultRead.operands h
  have kind := LocalKinding.proper op
  have body := IdentityLookup.body_at_arrow op fixedWell (LocalTrace.left kind) (LocalTrace.right kind)
  obtain ⟨_,two⟩ := firstTwo body
  obtain ⟨first,second⟩ := forced (LocalTrace.left kind) two
  exact identity_demands_incompatible prod first second

/-- The term declarations are closed, so any ambient kind variables can
be replaced by closed constructors before applying the obstruction. -/
private theorem close_kinds (h : HasType d [U,H] m t) : ∃ s, HasType [] [U,H] m s := by
  let sub := fun i : Nat => LookupHeads.constantAt (d[i]?.getD .star) U
  have valid : LocalSubstitution.Valid d [] sub := by
    intro i k look
    simpa [sub,look] using LookupHeads.constantAt_kind (d := []) k ku
  have typed := PointwiseSource.substitute_types h valid
  exact ⟨_,by simpa only [List.map_cons,List.map_nil,Shared.closed_sub ku,Shared.closed_sub kh] using typed⟩

/-- The two direct slots of h force both demands in any kind context, at every result type. -/
theorem twice_rejected (d : List Kind) (t : Ty) : ¬ HasType d [U,H] (.app (.lam twice) Term.identity) t := by
  intro h
  obtain ⟨_,typed⟩ := close_kinds h
  exact reject (fun two => ⟨_,two⟩) typed

/-- A further called occurrence preserves the obstruction in this term context. -/
theorem mixed_rejected (d : List Kind) (t : Ty) : ¬ HasType d [U,H] (.app (.lam mixed) Term.identity) t := by
  intro h
  obtain ⟨_,typed⟩ := close_kinds h
  apply reject _ typed
  intro p s use
  obtain ⟨_,_,op,_⟩ := ApplicationResultRead.operands use
  exact ⟨_,op⟩

private theorem reducts (head : F1.HasType [] g (.var 1) H) (y : F1.HasType [] g (.var 0) U) :
    F1.HasType [] g (Subject.inst twice Term.identity) (.arr U U) ∧
    F1.HasType [] g (Subject.inst mixed Term.identity) U := by
  have firstTwo : F1.HasType [] g (Subject.inst twice Term.identity) (.arr U U) := .app (.app head idU) idV
  exact ⟨firstTwo,.app firstTwo (.app (.inst idU ku) y)⟩

/-- Both reduced programs have concrete first-order typings in the fixed context. -/
theorem fixed_reducts :
    F1.HasType [] [U,H] (Subject.inst twice Term.identity) (.arr U U) ∧
    F1.HasType [] [U,H] (Subject.inst mixed Term.identity) U :=
  reducts (.var rfl kh) (.var rfl ku)

/-- Both unreduced programs recover those exact results once the free declarations can change. -/
theorem uniform_originals :
    F1.HasType [] (CriticalDemands.context 2) (.app (.lam twice) Term.identity) (.arr U U) ∧
    F1.HasType [] (CriticalDemands.context 2) (.app (.lam mixed) Term.identity) U := by
  have bottom : F1.HasKind [] FreeHeadLowering.bottom .star := .all (.var rfl)
  obtain ⟨one,two⟩ := reducts (g := CriticalDemands.context 2)
    (.inst (.var (a := FreeHeadLowering.bottom) rfl bottom) kh)
    (.inst (.var (a := FreeHeadLowering.bottom) rfl bottom) ku)
  exact ⟨(SaturatedCalls.Mixed.passed_exact_iff (n := 2) (vs := [])
      ((SaturatedCalls.Mixed.onlyPassed_iff 0 twice).mp (by decide)) idU).mpr one,
    (SaturatedCalls.Mixed.exact_iff (n := 2) (vs := []) .identity
      ((SaturatedCalls.Mixed.check_iff 0 mixed).mp (by decide))).mpr two⟩

end FrontierResearch.Lowering.FixedConsumer
