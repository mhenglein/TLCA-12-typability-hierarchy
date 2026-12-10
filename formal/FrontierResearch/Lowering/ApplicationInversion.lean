import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.ExactLookup
import FrontierResearch.Lowering.NormalInversion
import FrontierResearch.Lowering.OpenObservations

/-! A source-level inversion for a raw term application.

The ordinary `HasType` derivation hides the one type at which the function
and argument meet.  `ApplicationView` exposes that type in its `apply`
constructor.  Generalisation, instantiation and conversion on the result are
kept as separate constructors, so this is useful even when the result was
computed through an outer polymorphic type rather than by the application
rule itself.
-/
namespace FrontierResearch.Lowering.ApplicationInversion

open Problem5 Problem5.Omega
open ConversionCore LocalKinding LocalSubstitution
open LookupNormalForm NormalInversion

/-! ## General application inversion -/

inductive ApplicationView (f u : Term) : List Kind → List Ty → Ty → Prop where
  | apply (fn : HasType d g f (.arr a b)) (arg : HasType d g u a) :
      ApplicationView f u d g b
  | gen (inner : ApplicationView f u (q :: d) (g.map (Ty.rename Nat.succ)) b) :
      ApplicationView f u d g (.all q b)
  | inst (inner : ApplicationView f u d g (.all q b)) (ha : HasKind d a q) :
      ApplicationView f u d g (instantiate b a)
  | conv (inner : ApplicationView f u d g a) (cv : Conv a b)
      (hb : HasKind d b .star) : ApplicationView f u d g b

namespace ApplicationView

theorem typing (h : ApplicationView f u d g t) :
    HasType d g (.app f u) t := by
  induction h with
  | apply fn arg => exact .app fn arg
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem of_typing (h : HasType d g (.app f u) t) :
    ApplicationView f u d g t := by
  have aux : ∀ {m : Term} {d : List Kind} {g : List Ty} {t : Ty},
      HasType d g m t → ∀ f u, m = .app f u →
        ApplicationView f u d g t := by
    intro m d g t h
    induction h with
    | var look hk =>
        intro f u eq
        cases eq
    | lam ha hb ih =>
        intro f u eq
        cases eq
    | app fn arg =>
        intro f u eq
        cases eq
        exact .apply fn arg
    | gen inner ih =>
        intro f u eq
        exact .gen (ih f u eq)
    | inst inner ha ih =>
        intro f u eq
        exact .inst (ih f u eq) ha
    | conv inner cv hb ih =>
        intro f u eq
        exact .conv (ih f u eq) cv hb
  exact aux h f u rfl

end ApplicationView

/-! A variable-specialised application path.  Unlike `core_of_view`, this
certificate keeps the two lookup proofs at its leaf while retaining every
result operation around that leaf. -/
inductive VariableApplicationView (i j : Nat) : List Kind → List Ty → Ty → Prop where
  | apply (fn : HasType d g (.var i) (.arr a b))
      (arg : HasType d g (.var j) a) :
      VariableApplicationView i j d g b
  | gen (inner : VariableApplicationView i j (q :: d)
      (g.map (Ty.rename Nat.succ)) b) :
      VariableApplicationView i j d g (.all q b)
  | inst (inner : VariableApplicationView i j d g (.all q b))
      (ha : HasKind d a q) :
      VariableApplicationView i j d g (instantiate b a)
  | conv (inner : VariableApplicationView i j d g a) (cv : Conv a b)
      (hb : HasKind d b .star) :
      VariableApplicationView i j d g b

namespace VariableApplicationView

theorem typing (h : VariableApplicationView i j d g t) :
    HasType d g (.app (.var i) (.var j)) t := by
  induction h with
  | apply fn arg => exact .app fn arg
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem from_application
    (h : ApplicationView (.var i) (.var j) d g t) :
    VariableApplicationView i j d g t := by
  induction h with
  | apply fn arg => exact .apply fn arg
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem to_application
    (h : VariableApplicationView i j d g t) :
    ApplicationView (.var i) (.var j) d g t := by
  induction h with
  | apply fn arg => exact .apply fn arg
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem of_typing
    (h : HasType d g (.app (.var i) (.var j)) t) :
    VariableApplicationView i j d g t :=
  from_application (ApplicationView.of_typing h)

theorem iff :
    HasType d g (.app (.var i) (.var j)) t ↔
      VariableApplicationView i j d g t := by
  exact ⟨of_typing, typing⟩

end VariableApplicationView

/-- Exact iff/reconstruction form of application inversion.  The left-to-right
direction is a genuine inversion: one shared domain and both operand proofs
are returned at the actual application site. -/
theorem application_iff :
    HasType d g (.app f u) t ↔ ApplicationView f u d g t := by
  exact ⟨ApplicationView.of_typing, fun h => h.typing⟩

/-- The shared application witness survives a term-context renaming.  This
uses the unrestricted substitution/renaming proof from `SpliceOmega`, rather
than rebuilding the six typing cases here. -/
theorem application_rename
    (source : HasType d g (.app f u) t) (r : Nat → Nat)
    {g' : List Ty}
    (env : ∀ {i : Nat} {a : Ty}, g[i]? = some a → g'[r i]? = some a) :
    HasType d g' (.app (Subject.rename r f) (Subject.rename r u)) t := by
  simpa only [Subject.rename] using SpliceOmega.typing_rename source r env

/-! ## Variable-headed applications -/

/-- Extract the actual application site.  If result generalisation is retained
by the view, the returned context is correspondingly renamed and extended. -/
theorem core_of_view
    (view : ApplicationView f u d g t) :
    ∃ (e : List Kind) (h : List Ty) (domain result : Ty),
      HasType e h f (.arr domain result) ∧ HasType e h u domain := by
  induction view with
  | apply fn arg => exact ⟨_, _, _, _, fn, arg⟩
  | gen inner ih => exact ih
  | inst inner ha ih => exact ih
  | conv inner cv hb ih => exact ih

/-- Specialised lookup form for `f u` when both children are variables. -/
theorem variable_core_of_view
    (view : ApplicationView (.var i) (.var j) d g t) :
    ∃ (e : List Kind) (h : List Ty) (domain result : Ty),
      HasType e h (.var i) (.arr domain result) ∧
      HasType e h (.var j) domain :=
  core_of_view view

/-- Once the two extracted lookup targets are first-order, `ExactLookup`
reconstructs the same two lookups in F₁.  The declarations at the two slots
are supplied separately because the slots may be renamed or distinct. -/
theorem first_order_variable_core
    (ctx : F1.FirstContext e)
    (fnSlot : h[i]? = some fnDecl) (argSlot : h[j]? = some argDecl)
    (kFnDecl : F1.HasKind e fnDecl .star)
    (kArgDecl : F1.HasKind e argDecl .star)
    (kFn : F1.HasKind e (.arr domain result) .star)
    (kArg : F1.HasKind e domain .star)
    (fn : HasType e h (.var i) (.arr domain result))
    (arg : HasType e h (.var j) domain) :
    F1.HasType e h (.var i) (.arr domain result) ∧
      F1.HasType e h (.var j) domain := by
  exact ⟨(ExactLookup.variable_iff ctx fnSlot kFnDecl kFn).mp fn,
    (ExactLookup.variable_iff ctx argSlot kArgDecl kArg).mp arg⟩

/-! ## Church numeral one -/

def numeralOne : Term := .lam (.lam (.app (.var 1) (.var 0)))
def numeralOneBody : Term := .lam (.app (.var 1) (.var 0))

/-! The nested source certificate for E.  Its two `lam` constructors open the
term binders.  The innermost variable path carries the shared application
domain and both lookup proofs; its `gen`/`inst`/`conv` constructors preserve
the operations that lead from the application result to the requested type. -/
inductive NumeralOneBodyView : List Kind → List Ty → Ty → Prop where
  | lam (hk : HasKind d a .star)
      (inner : VariableApplicationView 1 0 d (a :: g) b) :
      NumeralOneBodyView d g (.arr a b)
  | gen (inner : NumeralOneBodyView (q :: d)
      (g.map (Ty.rename Nat.succ)) b) :
      NumeralOneBodyView d g (.all q b)
  | inst (inner : NumeralOneBodyView d g (.all q b))
      (ha : HasKind d a q) :
      NumeralOneBodyView d g (instantiate b a)
  | conv (inner : NumeralOneBodyView d g a) (cv : Conv a b)
      (hb : HasKind d b .star) :
      NumeralOneBodyView d g b

namespace NumeralOneBodyView

theorem typing (h : NumeralOneBodyView d g t) :
    HasType d g numeralOneBody t := by
  induction h with
  | lam hk inner =>
      exact .lam hk inner.typing
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem of_typing (h : HasType d g numeralOneBody t) :
    NumeralOneBodyView d g t := by
  have aux : ∀ {m : Term} {d : List Kind} {g : List Ty} {t : Ty},
      HasType d g m t → m = numeralOneBody → NumeralOneBodyView d g t := by
    intro m d g t h
    induction h with
    | var look hk =>
        intro eq
        cases eq
    | lam ha hb =>
        intro eq
        cases eq
        exact .lam ha (VariableApplicationView.of_typing hb)
    | app fn arg =>
        intro eq
        cases eq
    | gen inner ih =>
        intro eq
        exact .gen (ih eq)
    | inst inner ha ih =>
        intro eq
        exact .inst (ih eq) ha
    | conv inner cv hb ih =>
        intro eq
        exact .conv (ih eq) cv hb
  exact aux h rfl

end NumeralOneBodyView

inductive NumeralOneView : List Kind → List Ty → Ty → Prop where
  | lam (hk : HasKind d a .star)
      (inner : NumeralOneBodyView d (a :: g) b) :
      NumeralOneView d g (.arr a b)
  | gen (inner : NumeralOneView (q :: d)
      (g.map (Ty.rename Nat.succ)) b) :
      NumeralOneView d g (.all q b)
  | inst (inner : NumeralOneView d g (.all q b))
      (ha : HasKind d a q) :
      NumeralOneView d g (instantiate b a)
  | conv (inner : NumeralOneView d g a) (cv : Conv a b)
      (hb : HasKind d b .star) :
      NumeralOneView d g b

namespace NumeralOneView

theorem typing (h : NumeralOneView d g t) :
    HasType d g numeralOne t := by
  induction h with
  | lam hk inner => exact .lam hk inner.typing
  | gen inner ih => exact .gen ih
  | inst inner ha ih => exact .inst ih ha
  | conv inner cv hb ih => exact .conv ih cv hb

theorem of_typing (h : HasType d g numeralOne t) :
    NumeralOneView d g t := by
  have aux : ∀ {m : Term} {d : List Kind} {g : List Ty} {t : Ty},
      HasType d g m t → m = numeralOne → NumeralOneView d g t := by
    intro m d g t h
    induction h with
    | var look hk =>
        intro eq
        cases eq
    | lam ha hb =>
        intro eq
        cases eq
        exact .lam ha (NumeralOneBodyView.of_typing hb)
    | app fn arg =>
        intro eq
        cases eq
    | gen inner ih =>
        intro eq
        exact .gen (ih eq)
    | inst inner ha ih =>
        intro eq
        exact .inst (ih eq) ha
    | conv inner cv hb ih =>
        intro eq
        exact .conv (ih eq) cv hb
  exact aux h rfl

end NumeralOneView

theorem numeral_one_trace_iff :
    HasType d g numeralOne t ↔ NumeralOneView d g t := by
  exact ⟨NumeralOneView.of_typing, NumeralOneView.typing⟩

theorem numeral_one_source_trace
    (source : HasType d g numeralOne t) :
    Nonempty (NumeralOneView d g t) :=
  ⟨numeral_one_trace_iff.mp source⟩

/-! The next theorem is the useful specialization once both term lambdas have
been opened.  It leaves all result operations visible in the
`ApplicationView`; in particular, an inner `gen` followed by an `inst` is not
silently replaced by a direct application proof. -/
theorem numeral_one_body
    (view : ApplicationView (.var 1) (.var 0) d [x, f] t) :
    ∃ (e : List Kind) (h : List Ty) (domain result : Ty),
      HasType e h (.var 1) (.arr domain result) ∧
      HasType e h (.var 0) domain :=
  variable_core_of_view view

/-! A direct closed test at a polymorphic result. -/

def polymorphicType : Ty := .all .star (.arr (.var 0) (.var 0))
def polymorphicNumeralType : Ty :=
  .arr (.arr polymorphicType polymorphicType)
    (.arr polymorphicType polymorphicType)

private theorem polymorphic_kind : F1.HasKind [] polymorphicType .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem poly_numeral_typing :
    F1.HasType [] [] numeralOne polymorphicNumeralType := by
  have f : F1.HasType [] [polymorphicType, .arr polymorphicType polymorphicType] (.var 1)
      (.arr polymorphicType polymorphicType) :=
    .var (by simp) (.arr polymorphic_kind polymorphic_kind)
  have x : F1.HasType [] [polymorphicType, .arr polymorphicType polymorphicType]
      (.var 0) polymorphicType := .var (by simp) polymorphic_kind
  exact .lam (.arr polymorphic_kind polymorphic_kind)
    (.lam polymorphic_kind (.app f x))

/- The result path below is not vacuous: the application first returns the
polymorphic identity type, then eliminates that result at the closed type `U`.
It is a compact control for the `apply`/`inst` part of `ApplicationView`. -/
theorem polymorphic_application_control :
    ApplicationView (.var 1) (.var 0) []
      [polymorphicType, .arr polymorphicType polymorphicType]
      (instantiate (.arr (.var 0) (.var 0)) polymorphicType) := by
  have ku : HasKind [] polymorphicType .star :=
    F1.Embedding.hasKind_embed polymorphic_kind
  have fn : HasType [] [polymorphicType, .arr polymorphicType polymorphicType] (.var 1)
      (.arr polymorphicType polymorphicType) :=
    .var (by simp) (.arr ku ku)
  have arg : HasType [] [polymorphicType, .arr polymorphicType polymorphicType]
      (.var 0) polymorphicType := .var (by simp) ku
  exact .inst (.apply fn arg) ku

theorem polymorphic_result_control :
    HasType [] [] numeralOne polymorphicNumeralType ∧
      F1.HasType [] [] numeralOne polymorphicNumeralType := by
  exact ⟨F1.Embedding.hasType_embed poly_numeral_typing, poly_numeral_typing⟩

end FrontierResearch.Lowering.ApplicationInversion
