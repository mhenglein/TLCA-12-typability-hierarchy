import FrontierResearch.Lowering.ForwardingBoundary

/-! Two genuine higher-order choices on the computed function f x. Each
occurrence uses the same declarations for f and x; the function returned by
f x applies x to the value obtained from its argument. -/
namespace FrontierResearch.Lowering.ReturnedFunction
open Problem5 Problem5.Omega OmegaTrace
abbrev U := Rigid.unitTy
abbrev I := Conversion.identity
abbrev D := Ty.abs .star (.arr (.var 0) (.var 0))
abbrev hI := Ty.app (.var 0) I
abbrev hD := Ty.app (.var 0) D
abbrev endo (a b : Ty) := Ty.arr (.arr a b) (.arr a b)

def source := Ty.all Rigid.high (endo hI hD)
def declaration := Ty.all .star (.all .star (endo (.var 0) (.var 1)))
def v := Term.lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
private abbrev fx := Term.app (.var 2) (.var 1)
def client := Term.lam (.lam (.lam (.app (.app (.var 0) fx) fx)))

/-- The unchanged client applied to an arbitrary operator and operand.  The
raw term is shared by the fixed control below and by the source-only joint
criterion in `JointReturned`. -/
def programWith (operator operand : Term) := Term.app (.app client operator) operand

/-- The original public program, retained as the fixed-control specialization
of `programWith`. -/
def program (w : Term) := programWith v w

/-- The original client body with an arbitrary operator body and operand. -/
def programAt (body operand : Term) := programWith (.lam body) operand

def high : Bool → Ty
  | false => .abs Rigid.unary (.app (.var 0) U)
  | true => .abs Rigid.unary (.all .star
      (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))

def out : Bool → Ty
  | false => .arr U U
  | true => .all .star (endo (.var 0) (.var 0))

def request (i : Bool) := endo U (out i)
abbrev kType := Ty.arr (request false) (.arr (request true) U)
def result := Ty.arr kType U

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kend (ka : F1.HasKind d a .star) (kb : F1.HasKind d b .star) :
    F1.HasKind d (endo a b) .star := .arr (.arr ka kb) (.arr ka kb)
private theorem kout (i : Bool) : F1.HasKind d (out i) .star := by
  cases i with
  | false => exact .arr ku ku
  | true => exact .all (kend (.var rfl) (.var rfl))
private theorem kr (i : Bool) : F1.HasKind d (request i) .star := kend ku (kout i)
private theorem kk : F1.HasKind d kType .star := .arr (kr false) (.arr (kr true) ku)
private theorem khi : HasKind (Rigid.high :: d) hI .star := .app (.var rfl) (.abs (.var rfl))
private theorem khd : HasKind (Rigid.high :: d) hD .star := .app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))
private theorem ks : HasKind d source .star := .all (.arr (.arr khi khd) (.arr khi khd))
private theorem kp : F1.HasKind d declaration .star := .all (.all (kend (.var rfl) (.var rfl)))
private theorem kh (i : Bool) : HasKind d (high i) Rigid.high := by
  cases i with
  | false => exact .abs (.app (.var rfl) (F1.Embedding.hasKind_embed ku))
  | true => exact .abs (.all (.arr (.app (.var (i := 1) rfl) (.var rfl)) (.app (.var (i := 1) rfl) (.var rfl))))

theorem source_kind : HasKind d source .star := ks
theorem declaration_kind : F1.HasKind d declaration .star := kp
theorem high_kind (i : Bool) : HasKind d (high i) Rigid.high := kh i
theorem out_kind (i : Bool) : F1.HasKind d (out i) .star := kout i
theorem request_kind (i : Bool) : F1.HasKind d (request i) .star := kr i
theorem kType_kind : F1.HasKind d kType .star := kk

theorem supplier_types : HasType [] [] v (.arr U source) ∧ F1.HasType [] [] v (.arr U declaration) := by
  constructor
  · have kf := HasKind.arr (khi (d := [])) khd
    have x : HasType [Rigid.high] [hI,.arr hI hD,U] (.var 2) U :=
      .var rfl (F1.Embedding.hasKind_embed ku)
    have after : HasType [Rigid.high] [hI,.arr hI hD,U] (.var 2) (.arr hD hD) := .inst x khd
    exact .lam (F1.Embedding.hasKind_embed ku) (.gen (.lam kf (.lam khi
      (.app after (.app (.var (i := 1) rfl kf) (.var rfl khi))))))
  · have a : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
    have b : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
    have kf := F1.HasKind.arr a b
    have x : F1.HasType [.star,.star] [.var 0,.arr (.var 0) (.var 1),U] (.var 2) U := .var rfl ku
    have after : F1.HasType _ _ (.var 2) (.arr (.var 1) (.var 1)) := .inst x b
    exact .lam ku (.gen (.gen (.lam kf (.lam a (.app after (.app (.var (i := 1) rfl kf) (.var rfl a)))))))

private abbrev srcEnv := [kType,U,Ty.arr U source]
private abbrev dstEnv := [kType,U,Ty.arr U declaration]

private def use (i : Bool) : Trace [] srcEnv fx (request i) := by
  let base : Trace [] srcEnv fx source :=
    .app (.var (i := 2) rfl (.arr (F1.Embedding.hasKind_embed ku) ks)) (.var (i := 1) rfl (F1.Embedding.hasKind_embed ku))
  apply Trace.conv (.inst base (kh i)) _ (F1.Embedding.hasKind_embed (kr i))
  cases i <;> exact ConversionKeys.passes_conv 4 _

private theorem lowUse (i : Bool) : F1.HasType [] dstEnv fx (request i) := by
  have base : F1.HasType [] dstEnv fx declaration :=
    .app (.var (i := 2) rfl (.arr ku kp)) (.var (i := 1) rfl ku)
  have lowered := F1.HasType.inst (.inst base (kout i)) ku
  cases i <;> exact lowered

def clientTrace : Trace [] [] client (.arr (.arr U source) (.arr U result)) :=
  .lam (.arr (F1.Embedding.hasKind_embed ku) ks) (.lam (F1.Embedding.hasKind_embed ku)
    (.lam (F1.Embedding.hasKind_embed kk) (.app (.app (.var rfl (F1.Embedding.hasKind_embed kk)) (use false)) (use true))))

theorem source_choices : ComputedInstanceControls.highArguments clientTrace = [high false, high true] ∧
    ¬ Conv (request false) (request true) := by
  refine ⟨rfl,?_⟩
  intro eq
  exact (by decide : request false ≠ request true)
    (ObserverPairs.same_normal ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.isNormal_iff _).mp (by decide)) eq)

theorem source_at (witness : HasType [] [] w U) : HasType [] [] (program w) result :=
  .app (.app clientTrace.typing supplier_types.1) witness

theorem lower_at (witness : F1.HasType [] [] w U) : F1.HasType [] [] (program w) result :=
  .app (.app (.lam (.arr ku kp) (.lam ku (.lam kk
    (.app (.app (.var rfl kk) (lowUse false)) (lowUse true))))) supplier_types.2) witness

theorem concrete : HasType [] [] (program Term.identity) result ∧ F1.HasType [] [] (program Term.identity) result :=
  ⟨source_at (F1.Embedding.hasType_embed F1.polymorphicIdentity),lower_at F1.polymorphicIdentity⟩

private theorem payload (h : F1.Typable (program (ForwardingBoundary.discard u))) : F1.Typable u :=
  FixedResultReduction.argument_typable (FixedResultReduction.body_typable (FixedResultReduction.argument_typable h))

/-- For the erasing family even an arbitrary F₁ typing of the whole program
forces a typing of its payload. A typing of that payload suffices for the
prescribed common result and the two fixed supplier declarations. -/
theorem payload_iff (closed : SingleRedex.freeWidth u = 0) :
    (F1.Typable (program (ForwardingBoundary.discard u)) ↔ F1.Typable u) ∧
    (F1.HasType [] [] (program (ForwardingBoundary.discard u)) result ↔ F1.Typable u) := by
  have exactResult := fun (typed : F1.Typable u) => lower_at ((ForwardingBoundary.discard_iff closed).mpr typed)
  have anyResult := fun (exactTy : F1.HasType [] [] (program (ForwardingBoundary.discard u)) result) =>
    (show F1.Typable (program (ForwardingBoundary.discard u)) from ⟨[],[],result,trivial,by simp,exactTy⟩)
  exact ⟨⟨payload,fun typed => anyResult (exactResult typed)⟩,⟨fun typed => payload (anyResult typed),exactResult⟩⟩

/-- The operator v and both source choices stay fixed. Only the closed
supplier w varies over source typings at U. -/
theorem collapse_iff_clients :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ∀ {w}, HasType [] [] w U → F1.Typable (program w) := by
  constructor
  · intro all w h
    exact all _ ⟨[],[],result,by simp,source_at h⟩
  · intro all
    apply ForwardingBoundary.collapse_iff_discard.mpr
    intro u a h
    have closed := Nat.eq_zero_of_le_zero (SingleRedex.source_scope h)
    exact (ForwardingBoundary.discard_iff closed).mpr (payload (all (ForwardingBoundary.discard_source h)))

end FrontierResearch.Lowering.ReturnedFunction
