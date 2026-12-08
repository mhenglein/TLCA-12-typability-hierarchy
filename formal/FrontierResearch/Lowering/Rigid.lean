import FrontierResearch.Lowering.ConversionReflection

/-! Retype a whole derivation with one fixed free higher-order head.
All quantifier rules in the derivation are first order. An occurrence of the
head may inspect an arbitrary well-kinded unary argument in the source. -/
namespace FrontierResearch.Lowering.Rigid

open Problem5 Problem5.Omega ConversionCore
open F1 (FirstKind)

abbrev unary : Kind := .arr .star .star
abbrev high : Kind := .arr unary .star

/-- A closed, inhabited proper type, used uniformly at every observation. -/
def unitTy : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem unit_kind : F1.HasKind d unitTy .star :=
  .all (.arr (.var rfl) (.var rfl))

/-- Replace the final free variable H by λg.U and keep the local binders. -/
private def plug : Nat → Nat → Ty
  | 0 => fun | 0 => .abs unary unitTy | i+1 => .var i
  | n+1 => liftSub (plug n)

private theorem plug_local {n i : Nat} (hi : i < n) : plug n i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => change (plug n i).rename Nat.succ = _; rw [ih (by omega)]; rfl

private theorem plug_head (n : Nat) : plug n n = .abs unary unitTy := by
  induction n with
  | zero => rfl
  | succ n ih => change (plug n n).rename Nat.succ = _; rw [ih]; rfl

/-- An annotation of first-order shape, with the extra atom H G. Only G's
source kind matters. G may contain open variables and higher-order subterms. -/
inductive Shape : List Kind → Ty → Kind → Prop where
  | var : d[i]? = some k → [FirstKind k] → Shape d (.var i) k
  | arr : Shape d a .star → Shape d b .star → Shape d (.arr a b) .star
  | all : [FirstKind q] → Shape (q :: d) b .star → Shape d (.all q b) .star
  | abs : [FirstKind j] → Shape (.star :: d) b j → Shape d (.abs .star b) (.arr .star j)
  | app : [FirstKind j] → Shape d f (.arr .star j) → Shape d a .star → Shape d (.app f a) j
  | observe : HasKind (d ++ [high]) g unary → Shape d (.app (.var d.length) g) .star

theorem Shape.source (s : Shape d a k) : HasKind (d ++ [high]) a k := by
  induction s with
  | var h =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    exact .var ((List.getElem?_append_left lt).trans h)
  | arr _ _ ia ib => exact .arr ia ib
  | all _ ib => exact .all ib
  | abs _ ib => exact .abs ib
  | app _ _ iF ia => exact .app iF ia
  | observe hg => exact .app (.var List.getElem?_concat_length) hg

private def Represents (d : List Kind) (a A : Ty) (k : Kind) : Prop :=
  F1.HasKind d A k ∧ Conv (a.subst (plug d.length)) A

private theorem Shape.lower (s : Shape d a k) : ∃ A, Represents d a A k := by
  induction s with
  | var h =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨.var _, .var h, ?_⟩
    change Conv (plug _ _) (.var _)
    rw [plug_local lt]
    exact .refl
  | arr _ _ ia ib =>
    obtain ⟨_, ka, ca⟩ := ia; obtain ⟨_, kb, cb⟩ := ib
    exact ⟨_, .arr ka kb, .arr ca cb⟩
  | all _ ib => obtain ⟨_, kb, cb⟩ := ib; exact ⟨_, .all kb, .all cb⟩
  | abs _ ib => obtain ⟨_, kb, cb⟩ := ib; exact ⟨_, .abs kb, .abs cb⟩
  | app _ _ iF ia =>
    obtain ⟨_, kf, cf⟩ := iF; obtain ⟨_, ka, ca⟩ := ia
    exact ⟨_, .app kf ka, .app cf ca⟩
  | observe hg =>
    refine ⟨unitTy, unit_kind, ?_⟩
    simp only [Ty.subst, plug_head]
    exact .beta

/-- Structural source typing rules. Each extra premise describes the shape of
a source annotation. There is no F₁ term-typing premise. Conversion can use
an unrestricted Fω path. The free H is never generalized or instantiated. -/
inductive Deriv : List Kind → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → Shape d a .star → Deriv d g (.var i) a
  | lam : Shape d a .star → Deriv d (a :: g) m b → Deriv d g (.lam m) (.arr a b)
  | app : Deriv d g f (.arr a b) → Deriv d g u a → Shape d b .star →
      Deriv d g (.app f u) b
  | gen : [FirstKind k] → Deriv (k :: d) (g.map (Ty.rename Nat.succ)) m b →
      Deriv d g m (.all k b)
  | inst : [FirstKind k] → Deriv d g m (.all k b) → Shape (k :: d) b .star →
      Shape d a k → Deriv d g m (instantiate b a)
  | conv : Deriv d g m a → Conv a b → Shape d b .star → Deriv d g m b

theorem Deriv.source (h : Deriv d g m a) : HasType (d ++ [high]) g m a := by
  induction h with
  | var lookup sh => exact .var lookup sh.source
  | lam sh _ ih => exact .lam sh.source ih
  | app _ _ _ iF iu => exact .app iF iu
  | gen _ ih => exact .gen ih
  | inst _ _ sa ih => exact .inst ih sa.source
  | conv _ eq sb ih => exact .conv ih eq sb.source

private inductive Env (d : List Kind) : List Ty → List Ty → Prop where
  | nil : Env d [] []
  | cons : Represents d a A .star → Env d g G → Env d (a :: g) (A :: G)

private theorem Env.lookup {i : Nat} (env : Env d g G) (h : g[i]? = some a) :
    ∃ A, G[i]? = some A ∧ Represents d a A .star := by
  induction env generalizing i with
  | nil => simp at h
  | cons rp rest ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj h; exact ⟨_, rfl, rp⟩
    | succ i => exact ih h

private theorem kind_shift (h : F1.HasKind d a k) : F1.HasKind (q :: d) (a.rename Nat.succ) k := by
  rw [← ConversionNormal.substVarRename]
  exact F1.Boundary.kind_subst h (fun {_ _} hi _ => .var hi)

private theorem Env.shift (env : Env d g G) :
    Env (q :: d) (g.map (Ty.rename Nat.succ)) (G.map (Ty.rename Nat.succ)) := by
  induction env with
  | nil => exact .nil
  | @cons a A _ _ rp _ ih =>
    have e : (a.rename Nat.succ).subst (plug (q :: d).length) =
        (a.subst (plug d.length)).rename Nat.succ := by rw [tySR, tyRS]; rfl
    exact .cons ⟨kind_shift rp.1, e ▸ ConversionNormal.convRename rp.2 Nat.succ⟩ ih

private theorem raw_sub {a b : Ty} (h : Conv a b) (s : Nat → Ty) :
    Conv (a.subst s) (b.subst s) := by
  obtain ⟨w, haw, hbw⟩ := convJoin h
  have each {t u : Ty} (h : Star t u) : Star (t.subst s) (u.subst s) := by
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact .tail ih (parSub step (fun i => parRefl (s i)))
  exact (starToConv (each haw)).trans (starToConv (each hbw)).sym

private theorem inst_both {b B a A : Ty} (cb : Conv b B) (ca : Conv a A) :
    Conv (instantiate b a) (instantiate B A) := by
  have arg : Conv (instantiate B a) (instantiate B A) := by
    obtain ⟨w, hw1, hw2⟩ := convJoin ca
    have each {t u : Ty} (h : Star t u) : Star (instantiate B t) (instantiate B u) := by
      induction h with
      | refl => exact .refl
      | tail _ step ih => exact .tail ih (parInst (parRefl B) step)
    exact (starToConv (each hw1)).trans (starToConv (each hw2)).sym
  exact (raw_sub cb _).trans arg

private theorem retype (h : F1.HasType d G m a) (hb : F1.HasKind d b .star) (c : Conv a b) :
    F1.HasType d G m b :=
  .conv h (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper h) hb c) hb

private theorem Deriv.translate (h : Deriv d g m a) {G : List Ty} (env : Env d g G) :
    ∃ A, Represents d a A .star ∧ F1.HasType d G m A := by
  induction h generalizing G with
  | var hv _ =>
    obtain ⟨A, hA, r⟩ := env.lookup hv
    exact ⟨A, r, .var hA r.1⟩
  | lam sa _ ih =>
    obtain ⟨_, ra⟩ := sa.lower
    obtain ⟨_, rb, typer⟩ := ih (.cons ra env)
    exact ⟨_, ⟨.arr ra.1 rb.1, .arr ra.2 rb.2⟩, .lam ra.1 typer⟩
  | app _ _ sb iF iu =>
    obtain ⟨_, rf, tf⟩ := iF env
    obtain ⟨_, ra, tu⟩ := iu env
    obtain ⟨_, rb⟩ := sb.lower
    exact ⟨_, rb, .app (retype tf (.arr ra.1 rb.1) (rf.2.sym.trans (.arr ra.2 rb.2))) tu⟩
  | gen _ ih =>
    obtain ⟨_, rb, tb⟩ := ih env.shift
    exact ⟨_, ⟨.all rb.1, .all rb.2⟩, .gen tb⟩
  | inst _ sb sa ih =>
    obtain ⟨_, rf, tf⟩ := ih env
    obtain ⟨_, rb⟩ := sb.lower
    obtain ⟨_, ra⟩ := sa.lower
    have applied := F1.HasType.inst (retype tf (.all rb.1) (rf.2.sym.trans (.all rb.2))) ra.1
    refine ⟨_, ⟨F1.Boundary.kind_instantiate rb.1 ra.1, ?_⟩, applied⟩
    rw [instSub]
    exact inst_both rb.2 ra.2
  | conv _ eq sb ih =>
    obtain ⟨_, ra, ta⟩ := ih env
    obtain ⟨_, rb⟩ := sb.lower
    exact ⟨_, rb, retype ta rb.1 (ra.2.sym.trans ((raw_sub eq _).trans rb.2))⟩

private theorem lower_env (sh : ∀ a ∈ g, Shape d a .star) :
    ∃ G, Env d g G ∧ (∀ A ∈ G, F1.HasKind d A .star) := by
  induction g with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons a g ih =>
    obtain ⟨A, ra⟩ := (sh a (by simp)).lower
    obtain ⟨G, env, ks⟩ := ih (fun t ht => sh t (List.mem_cons_of_mem _ ht))
    refine ⟨A :: G, .cons ra env, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ra.1
    · exact ks _ ht

/-- The original context and result may change. The subject M stays identical.
Covers every shape-certified derivation, with no bound on its term or proof size. -/
theorem same_term (h : Deriv d g m a) (ctx : F1.FirstContext d)
    (sh : ∀ t ∈ g, Shape d t .star) : F1.Typable m := by
  obtain ⟨G, env, ks⟩ := lower_env sh
  obtain ⟨A, _, ha⟩ := h.translate env
  exact ⟨d, G, A, ctx, ks, ha⟩

/-- A final high generalization and even an arbitrary final high instantiation
keep the same subject. They may be discarded when only typability is required. -/
theorem final_high_instance (h : Deriv [] [] m b) (arg : HasKind [] f high) :
    HasType [] [] m (instantiate b f) ∧ F1.Typable m := by
  have gen : HasType [] [] m (.all high b) := .gen h.source
  exact ⟨.inst gen arg, same_term h trivial (by simp)⟩

/-- Concrete inhabited control. The unary constructor argument is the locally
bound variable g in H g. The same term declaration for s is used n times. -/
theorem open_argument_numerals (n : Nat) :
    ∃ b, Deriv [] [] (F1.Q010.numeral n) (.all unary b) ∧
      F1.Typable (F1.Q010.numeral n) := by
  let a : Ty := .app (.var 1) (.var 0)
  have sa : Shape [unary] a .star := .observe (.var rfl)
  have sf := Shape.arr sa sa
  have step : Deriv [unary] [a, .arr a a] (.var 1) (.arr a a) := .var rfl sf
  have body (j : Nat) : Deriv [unary] [a, .arr a a] (F1.Q010.iterTerm (.var 1) (.var 0) j) a := by
    induction j with
    | zero => exact .var rfl sa
    | succ j ih => exact .app step ih sa
  have h : Deriv [] [] (F1.Q010.numeral n) (.all unary (.arr (.arr a a) (.arr a a))) :=
    .gen (.lam sf (.lam sa (body n)))
  exact ⟨_, h, same_term h trivial (by simp)⟩

end FrontierResearch.Lowering.Rigid
