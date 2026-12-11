import FrontierResearch.Lowering.ReplacementConsumer
import FrontierResearch.Lowering.ComputedInstanceControls

/-! The closed program (λz.z (z I I) I) K uses the same z twice.
One call has an argument Q whose normal form binds an order-two variable.
Both source and lowered programs return U. -/
namespace FrontierResearch.Lowering.ReplacementConsumerExample
open Problem5 Problem5.Omega OmegaTrace ReplacementConsumer

private abbrev u := Rigid.unitTy
private abbrev q := Representability.quantified
private abbrev obs := Ty.app (.var 0) Conversion.identity
def original : Ty := .all Rigid.high (.arr u (.arr obs u))
def declaration : Ty := .all .star (.arr u (.arr (.var 0) u))
private abbrev want (x : Ty) := Ty.arr u (.arr x u)
private abbrev param (high : Bool) := if high then q else u

private theorem ku : F1.HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem ko : HasKind (Rigid.high :: d) obs .star := .app (.var rfl) (.abs (.var rfl))
private theorem kq : HasKind d q .star := .all (.arr ko ko)
private theorem ka : HasKind d original .star :=
  .all (.arr (F1.Embedding.hasKind_embed ku) (.arr ko (F1.Embedding.hasKind_embed ku)))
private theorem kp : F1.HasKind d declaration .star := .all (.arr ku (.arr (.var rfl) ku))
private theorem kpicked (high : Bool) : HasKind d (param high) .star := by
  cases high <;> first | exact kq | exact F1.Embedding.hasKind_embed ku

/-- K supplies P before either of the caller's choices is known. -/
theorem supplies : F1.HasType [] [] Term.kestrel declaration ∧ HasType [] [declaration] (.var 0) original := by
  constructor
  · exact .gen (.lam ku (.lam (.var rfl) (.var (i := 1) rfl ku)))
  · apply HasType.gen (g := [declaration])
    exact .inst (.var (i := 0) (a := declaration) rfl (F1.Embedding.hasKind_embed kp)) ko

private def call (high : Bool) : Trace [] [original] (.var 0) (want (param high)) := by
  let f : HasKind [] (.abs Rigid.unary (param high)) Rigid.high := .abs (kpicked high)
  apply Trace.conv (.inst (.var (i := 0) (g := [original]) rfl ka) f) _ (.arr (F1.Embedding.hasKind_embed ku)
    (.arr (kpicked high) (F1.Embedding.hasKind_embed ku)))
  cases high <;> exact ConversionKeys.passes_conv 2 _

private def atU : Trace [] [original] Term.identity u := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private def atQ : Trace [] [original] Term.identity q := .gen (.lam ko (.var rfl ko))

abbrev body := Term.app (.app (.var 0) (.app (.app (.var 0) Term.identity) Term.identity)) Term.identity
abbrev program := Term.app (.lam body) Term.kestrel

def client : Trace [] [original] body u :=
  .app (.app (call true) (.app (.app (call false) atU) atU)) atQ

/-- Read the two actual high arguments directly from the source proof. -/
theorem high_arguments : ComputedInstanceControls.highArguments client =
    [.abs Rigid.unary q, .abs Rigid.unary u] ∧
    (Ty.abs Rigid.unary q) ≠ .abs Rigid.unary u := by decide

/-- The offending call has exact result U → Q → U. No first-order
constructor is convertible to Q, which is inhabited by I. -/
theorem high_argument :
    HasType [] [] Term.identity q ∧ ¬ ∃ b, F1.HasKind [] b .star ∧ Conv q b := by
  refine ⟨.gen (.lam ko (.var rfl ko)),?_⟩
  rintro ⟨b,kb,eq⟩
  exact Representability.no_component_representative ⟨b,kb,
    (show Conv Representability.component q from .beta).trans eq⟩

/-- Two genuine high instantiations are replayed at one declaration. The
raw program and its final type agree in the two systems. -/
theorem whole_program :
    check headOnly client = true ∧ HasType [] [] program u ∧ F1.HasType [] [] program u := by
  have sourceK := (ApplicationDependency.of_lookup supplies.1 supplies.2).1
  exact ⟨rfl,.app (.lam ka client.typing) sourceK,
    (whole supplies.1 supplies.2 client rfl).exact_typing trivial (by intro t mem; cases mem) ku⟩

/-- At the same source declaration a higher-order call on the computed
term (λx.x) z falls outside this position test. -/
def computed : Trace [] [original] (.app Term.identity (.var 0))
    (instantiate (.arr u (.arr obs u)) (.abs Rigid.unary q)) :=
  .inst (.app (.lam ka (.var (i := 0) rfl ka)) (.var (i := 0) rfl ka)) (.abs kq)

theorem computed_rejected : check headOnly computed = false := rfl

end FrontierResearch.Lowering.ReplacementConsumerExample
