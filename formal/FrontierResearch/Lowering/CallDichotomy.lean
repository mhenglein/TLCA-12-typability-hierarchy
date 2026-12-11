import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.SharedLookup
import FrontierResearch.Lowering.FreeHeadLowering
import FrontierResearch.Lowering.TerminalInputs
import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.RigidAtoms

/-! A function that calls its parameter and then returns that parameter
can have two very different sorts of types. One declaration must make
a single choice before any of its clients specialize it. -/
namespace FrontierResearch.Lowering.CallDichotomy
open Problem5 Problem5.Omega ConversionCore NormalInversion LocalKinding
open OpenObservations FiniteClients DomainHeads

/-- A type with an arrow under a universal prefix, up to conversion.
The predicate checks the arrow endpoints before the prefix is closed. -/
inductive Form (law : Ty → Ty → Prop) : Ty → Prop where
  | arrow : law a b → Conv (.arr a b) t → Form law t
  | all : Form law b → Conv (.all k b) t → Form law t

/-- Every lambda typing has an arrow under its leading quantifiers. -/
abbrev Ends (t : Ty) := Form (fun _ _ => True) t

private structure Stable (law : Ty → Ty → Prop) : Prop where
  sub : ∀ {a b}, law a b → ∀ s : Nat → Ty, law (a.subst s) (b.subst s)
  conv : ∀ {a b c d}, law a b → Conv a c → Conv b d → law c d

private theorem Form.conv (h : Form law a) (cv : Conv a b) : Form law b := by
  cases h with
  | arrow prop old => exact .arrow prop (old.trans cv)
  | all body old => exact .all body (old.trans cv)

private theorem Form.sub (h : Form law a) (ok : Stable law) (s : Nat → Ty) :
    Form law (a.subst s) := by
  induction h generalizing s with
  | arrow prop cv => exact .arrow (ok.sub prop s) (Rigid.raw_sub cv s)
  | all _ cv ih => exact .all (ih (liftSub s)) (Rigid.raw_sub cv s)

private theorem Form.inst (h : Form law (.all k b)) (ok : Stable law) (a : Ty) :
    Form law (instantiate b a) := by
  cases h with
  | arrow _ cv => exact (arrow_not_all cv).elim
  | all inner cv =>
    obtain ⟨rfl,same⟩ := all_parts cv
    exact (inner.sub ok (oneSub a)).conv (inst_congr same .refl)

private theorem Form.ends (h : Form law (.arr a b)) (ok : Stable law) : law a b := by
  cases h with
  | all _ cv => exact (arrow_not_all cv.sym).elim
  | arrow prop cv =>
    obtain ⟨l,r⟩ := RigidAtoms.conv_arr_parts cv
    exact ok.conv prop l r

private theorem Form.shift (h : Form law a) (ok : Stable law) :
    Form law (a.rename Nat.succ) := by
  rw [← ConversionNormal.substVarRename]
  exact h.sub ok _

private theorem Form.lookup (h : Form law a) (ok : Stable law)
    (slot : g[i]? = some a) (use : HasType d g (.var i) t) : Form law t := by
  have aux {d : List Kind} {g : List Ty} {m : Term} {t : Ty} (typed : HasType d g m t) : ∀ i, m = .var i → ∀ a, g[i]? = some a →
      Form law a → Form law t := by
    induction typed with
    | var look _ =>
      intro i eq a hit shape
      cases eq
      cases (Option.some.inj (look.symm.trans hit))
      exact shape
    | lam | app => intro i eq; cases eq
    | gen _ ih =>
      intro i eq p pos shape
      exact .all (ih i eq _ (Finite.map_getElem? _ pos) (shape.shift ok)) .refl
    | inst _ _ ih => exact fun i eq p pos shape => (ih i eq p pos shape).inst ok _
    | conv _ cv _ ih => exact fun i eq p pos shape => (ih i eq p pos shape).conv cv
  exact aux use i rfl a slot h

private theorem ends_stable : Stable (fun _ _ => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

theorem lambda_ends (typed : HasType d g m t) (lam : m = .lam b) : Ends t := by
  induction typed with
  | var | app => cases lam
  | lam => exact .arrow trivial .refl
  | gen _ ih => exact .all (ih lam) .refl
  | inst _ _ ih => exact (ih lam).inst ends_stable _
  | conv _ cv _ ih => exact (ih lam).conv cv

private theorem no_rigid (rigid : LookupHeads.Rigid t) (h : Ends t) : False := by
  cases h with
  | arrow _ cv => exact LookupHeads.rigid_not_arrow rigid cv.sym
  | all _ cv => exact LookupHeads.rigid_not_all rigid cv.sym

theorem not_bottom : ¬ Ends FreeHeadLowering.bottom := by
  intro h
  cases h with
  | arrow _ cv => exact arrow_not_all cv
  | all inner cv =>
    obtain ⟨_,same⟩ := all_parts cv
    exact no_rigid .var (inner.conv same)

private theorem strip (qs : List Kind) (h : Ends (quantify qs t)) : Ends t := by
  induction qs generalizing t with
  | nil => exact h
  | cons k qs ih =>
    have head : Ends (.all k t) := ih h
    cases head with
    | arrow _ cv => exact (arrow_not_all cv).elim
    | all body cv => exact body.conv (all_parts cv).2

private theorem closePrefix (qs : List Kind) (h : Ends t) : Ends (quantify qs t) := by
  induction qs generalizing t with
  | nil => exact h
  | cons k qs ih => exact ih (t := .all k t) (.all h .refl)

/-- The head inside a callable declaration is either an arrow or a variable
bound in the declaration itself. In the latter case no external substitution
can make that declaration the type of a lambda. -/
theorem callable (ka : HasKind d a .star) (lookup : HasType d [a] (.var 0) (.arr u v)) :
    Ends a ∨ ∀ s : Nat → Ty, ¬ Ends (a.subst s) := by
  obtain ⟨ks,b,decl,kb,normal,term,read⟩ := TerminalInputs.from_declaration ka
  rcases LookupHeads.omega_proper_cases normal kb with ⟨q,w,rfl⟩ | ⟨x,y,rfl⟩ | ⟨i,h,sp⟩
  · exact (term q w .refl).elim
  · exact .inl ((closePrefix ks (.arrow trivial .refl : Ends (.arr x y))).conv decl.sym)
  by_cases internal : i < ks.length
  · right
    intro s good
    have lifted := good.conv (Rigid.raw_sub decl s)
    rw [IdentityDomain.quantify_subst] at lifted
    exact no_rigid (sp.sub_variable _ (ProducersSyntax.lift_local s internal)) (strip ks lifted)
  · obtain ⟨xs,args,cv⟩ := (read (proper lookup) (fun _ _ h => arrow_not_all h)).mp lookup
    have pos : xs.length + (i - ks.length) = i := by rw [args.length_eq]; omega
    have rigid := sp.sub_variable (prefixSub xs) (pos ▸ tail_slot xs (i - ks.length))
    exact (LookupHeads.rigid_not_arrow rigid cv).elim

private def refuses (a _ : Ty) := ∀ s : Nat → Ty, ¬ Ends (a.subst s)
private def returnsArrow (_ b : Ty) := Ends b

private theorem refuses_stable : Stable refuses := by
  constructor
  · intro a b h r s
    rw [tySS]
    exact h _
  · intro a b c d h cv _ s good
    exact h s (good.conv (Rigid.raw_sub cv.sym s))

private theorem returns_stable : Stable returnsArrow :=
  ⟨fun h s => Form.sub h ends_stable s, fun h _ cv => Form.conv h cv⟩

/-- The same shared declaration either rejects every lambda argument or
forces an arrow under the leading quantifiers of every application result. -/
def Dichotomy (p : Ty) : Prop := Form refuses p ∨ Form returnsArrow p

private theorem Dichotomy.gen (h : Dichotomy p) : Dichotomy (.all q p) :=
  h.imp (fun r => .all r .refl) (fun r => .all r .refl)

private theorem Dichotomy.inst (h : Dichotomy (.all q p)) (a : Ty) :
    Dichotomy (instantiate p a) :=
  h.imp (fun r => r.inst refuses_stable a) (fun r => r.inst returns_stable a)

private theorem Dichotomy.conv (h : Dichotomy p) (cv : Conv p t) : Dichotomy t :=
  h.imp (fun r => r.conv cv) (fun r => r.conv cv)

private theorem application (typed : HasType d g m t) :
    ∀ i v, m = .app (.var i) v → ∀ p, g[i]? = some p → Form returnsArrow p → Ends t := by
  induction typed with
  | var | lam => intro i v eq; cases eq
  | app op _ _ _ =>
    intro i v eq p look shape
    cases eq
    exact (shape.lookup returns_stable look op).ends returns_stable
  | gen _ ih =>
    intro i v eq p look shape
    exact .all (ih i v eq _ (Finite.map_getElem? _ look) (shape.shift returns_stable)) .refl
  | inst _ _ ih => exact fun i v eq p l h => (ih i v eq p l h).inst ends_stable _
  | conv _ cv _ ih => exact fun i v eq p l h => (ih i v eq p l h).conv cv

theorem Dichotomy.result (h : Dichotomy p)
    (first : HasType d g (.app (.var i) (.lam b)) t) (slot : g[i]? = some p)
    (second : HasType e g' (.app (.var j) v) t') (slot' : g'[j]? = some p) :
    Ends t' := by
  rcases h with refuse | out
  · obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands first
    have bad := (refuse.lookup refuses_stable slot op).ends refuses_stable
    have good := lambda_ends arg rfl
    exact (bad Ty.var (by rw [tyIdentity]; exact good)).elim
  · exact application second j v rfl p slot' out


/-- G = λx.(λ_.x) (x x). The check x x is erased at run time. -/
def guardBody : Term := .app (.lam (.var 1)) (.app (.var 0) (.var 0))

def guard : Term := .lam guardBody

/-- f (z (f I)), with f at index zero and the free z at index one. -/
def client : Term := .app (.var 0) (.app (.var 1) (.app (.var 0) Term.identity))

def program : Term := .app (.lam client) guard

private theorem shift_wf {g : List Ty} (wf : ∀ t ∈ g, HasKind d t .star) :
    ∀ t ∈ g.map (Ty.rename Nat.succ), HasKind (k :: d) t .star := by
  intro t mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact ProducersSyntax.omega_rename (wf a ha) (fun h => h)

/-- At the lambda rule the erased call makes x callable. Preservation
through the body step to x lets us read the result from the very same
parameter declaration. Outer type rules cannot switch alternatives. -/
theorem shared (typed : HasType d g m t) (eq : m = guard)
    (wf : ∀ a ∈ g, HasKind d a .star) : Dichotomy t := by
  induction typed with
  | var | app => cases eq
  | @lam d a g m b ka body _ =>
    cases eq
    obtain ⟨_,_,_,xx⟩ := ApplicationResultRead.operands body
    obtain ⟨_,_,op,_⟩ := ApplicationResultRead.operands xx
    have look := (SharedLookup.slot_iff ka (g := a :: g) (i := 0) rfl).mp op
    rcases callable ka look with arrow | deny
    · have returned : HasType d (a :: g) (.var 0) b := SpliceOmega.typing_steps body (by
        intro t mem
        rcases List.mem_cons.mp mem with rfl | next
        · exact ka
        · exact wf _ next) (.cons (.beta _ _) (.refl _))
      exact .inr (.arrow (arrow.lookup ends_stable rfl returned) .refl)
    · exact .inl (.arrow deny .refl)
  | gen _ ih => exact (ih eq (shift_wf wf)).gen
  | inst _ _ ih => exact (ih eq wf).inst _
  | conv _ cv _ ih => exact (ih eq wf).conv cv

/-- Both calls in the body look up the declaration supplied by the
single outer lambda. The argument I rules out the refusal alternative. -/
theorem result (typed : HasType d g m t) (eq : m = program)
    (wf : ∀ a ∈ g, HasKind d a .star) : Ends t := by
  induction typed with
  | var | lam => cases eq
  | app fn arg _ _ =>
    cases eq
    obtain ⟨a,s,body,dom,cod⟩ := arrow_lambda fn
    obtain ⟨_,_,_,middle⟩ := ApplicationResultRead.operands body
    obtain ⟨_,_,_,first⟩ := ApplicationResultRead.operands middle
    exact (((shared arg rfl wf).conv dom.sym).result first rfl body rfl).conv cod
  | gen _ ih => exact .all (ih eq (shift_wf wf)) .refl
  | inst _ _ ih => exact (ih eq wf).inst ends_stable _
  | conv _ cv _ ih => exact (ih eq wf).conv cv

private theorem abstracted (typed : HasType d g m t) (eq : m = .lam program)
    (wf : ∀ a ∈ g, HasKind d a .star) : Form returnsArrow t := by
  induction typed with
  | var | app => cases eq
  | lam ka body _ =>
    cases eq
    exact .arrow (result body rfl (by
      intro a mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ka
      · exact wf _ rest)) .refl
  | gen _ ih => exact .all (ih eq (shift_wf wf)) .refl
  | inst _ _ ih => exact (ih eq wf).inst returns_stable _
  | conv _ cv _ ih => exact (ih eq wf).conv cv

/-- Binding the free z gives a closed example with no bottom codomain,
regardless of which domain is proposed for z. -/
theorem closed_result (typed : HasType d g (.lam program) (.arr a b))
    (wf : ∀ x ∈ g, HasKind d x .star) : Ends b :=
  (abstracted typed rfl wf).ends returns_stable

end FrontierResearch.Lowering.CallDichotomy
