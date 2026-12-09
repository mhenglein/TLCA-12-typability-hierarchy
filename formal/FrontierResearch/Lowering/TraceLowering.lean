import FrontierResearch.Lowering.OmegaTrace
import FrontierResearch.Lowering.SourceForms

/-! A sufficient condition on an original Fω proof tree. The test examines
source declarations and constructor outputs. No target type, typing, or
successful reconstruction is part of it. -/
namespace FrontierResearch.Lowering.TraceLowering

open Problem5 Problem5.Omega OmegaTrace
open ProducersSyntax SourceForms ConversionCore

/-- The only internal tests are at term-lambda domains and constructor
instances. The other four term rules impose no local shape restriction. -/
def Admissible (p : Policy) : {d : List Kind} → {g : List Ty} → {m : Term} → {a : Ty} →
    Trace d g m a → Prop
  | _, _, _, _, .var _ _ => True
  | d, _, _, _, @Trace.lam _ a _ _ _ _ body => Fits p d a ∧ Admissible p body
  | _, _, _, _, .app f u => Admissible p f ∧ Admissible p u
  | _, _, _, _, .gen body => Admissible p body
  | d, _, _, _, @Trace.inst _ _ _ k _ u body _ =>
      Admissible p body ∧ ∀ i, Fits p d ((p.obs k i).apply u)
  | _, _, _, _, .conv body _ _ => Admissible p body

private theorem star_arrow (h : Star (.arr a b) t) :
    ∃ x y, t = .arr x y ∧ Star a x ∧ Star b y := by
  induction h with
  | refl => exact ⟨_, _, rfl, .refl, .refl⟩
  | tail _ step ih =>
    obtain ⟨x, y, rfl, hx, hy⟩ := ih
    cases step with
    | arr l r => exact ⟨_, _, rfl, .tail hx l, .tail hy r⟩

private theorem star_all (h : Star (.all k b) t) :
    ∃ u, t = .all k u ∧ Star b u := by
  induction h with
  | refl => exact ⟨_, rfl, .refl⟩
  | tail _ step ih =>
    obtain ⟨x, rfl, hx⟩ := ih
    cases step with
    | all s => exact ⟨_, rfl, .tail hx s⟩

private theorem as_arrow (hc : Canon p d c) (eq : Conv (.arr a b) (c.realize .source)) :
    ∃ x y, c = .arr x y ∧ Canon p d x ∧ Canon p d y ∧
      Conv a (x.realize .source) ∧ Conv b (y.realize .source) := by
  obtain ⟨t, l, r⟩ := convJoin eq
  obtain rfl := ConversionNormal.normalStarEq (canon_normal p hc) r
  obtain ⟨a', b', root, l, r⟩ := star_arrow l
  cases hc with
  | @var _ n k i head => exact False.elim (columnAt_ne_arr p d n k head i root)
  | arr x y =>
    change Ty.arr _ _ = Ty.arr _ _ at root
    obtain ⟨rfl, rfl⟩ := Ty.arr.inj root
    exact ⟨_, _, rfl, x, y, starToConv l, starToConv r⟩
  | all _ => cases root

private theorem as_all (hc : Canon p d c) (eq : Conv (.all k b) (c.realize .source)) :
    ∃ x : Code (world p (k :: d)), c = .all (frame p k) x ∧
      Canon p (k :: d) x ∧ Conv b (x.realize .source) := by
  obtain ⟨t, l, r⟩ := convJoin eq
  obtain rfl := ConversionNormal.normalStarEq (canon_normal p hc) r
  obtain ⟨b', root, l⟩ := star_all l
  cases hc with
  | @var _ n j i head => exact False.elim (columnAt_ne_all p d n j head i root)
  | arr _ _ => cases root
  | @all _ j x h =>
    change Ty.all j _ = Ty.all k _ at root
    obtain ⟨rfl, rfl⟩ := Ty.all.inj root
    exact ⟨_, rfl, h, starToConv l⟩

/-- Each raw term variable keeps one compatible declaration at all lookups. -/
inductive Context (p : Policy) (d : List Kind) :
    List Ty → List (Code (world p d)) → Prop where
  | nil : Context p d [] []
  | cons : Canon p d c → Conv t (c.realize .source) →
      Context p d g cs → Context p d (t :: g) (c :: cs)

private theorem Context.get {i : Nat} (env : Context p d g cs) (look : g[i]? = some t) :
    ∃ c, cs[i]? = some c ∧ Canon p d c ∧ Conv t (c.realize .source) := by
  induction env generalizing i with
  | nil => simp at look
  | cons hc eq _ ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj look; exact ⟨_, rfl, hc, eq⟩
    | succ n => exact ih look

private theorem Context.weakened (env : Context p d g cs) (k : Kind) :
    Context p (k :: d) (g.map (Ty.rename Nat.succ))
      (cs.map (Code.rename (Column.there (b := frame p k)))) := by
  induction env with
  | nil => exact .nil
  | cons hc eq _ ih =>
    apply Context.cons (weaken p hc) _ ih
    have shift {c : Code (world p d)} {t} (e : Conv t (c.realize .source)) :
        Conv (t.rename Nat.succ) ((c.rename (Column.there (b := frame p k))).realize .source) := by
      rw [realize_weaken]
      exact ConversionNormal.convRename e Nat.succ
    exact shift eq

private theorem choose_context (ok : ∀ t ∈ g, Fits p d t) : ∃ ctx, Context p d g ctx := by
  induction g with
  | nil => exact ⟨[], .nil⟩
  | cons h g ih =>
    obtain ⟨c, hc, eq⟩ := represents p (ok h (.head _))
    obtain ⟨ctx, hctx⟩ := ih (fun t ht => ok t (.tail _ ht))
    exact ⟨_, .cons hc eq hctx⟩

private theorem finite_choice {n : Nat} {α : Type} {P : Fin n → α → Prop}
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin n → α, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨first, head⟩ := h 0
    obtain ⟨rest, tail⟩ := ih (P := fun i => P i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases first rest, Fin.cases head tail⟩

private theorem inst_congr (k : Kind) (eq : Conv a b) (u : Ty) :
    Conv (instantiate a u) (instantiate b u) :=
  (Conv.beta (k := k)).sym.trans ((Conv.app (Conv.abs eq) Conv.refl).trans Conv.beta)

/-- Bottom-up reconstruction. A context fixes the declaration at each lookup.
No code for the result or for any intermediate application is supplied. -/
private theorem compile (t : Trace d g m a) (ok : Admissible p t) (ctx : Context p d g cs) :
    ∃ c, Canon p d c ∧ Conv a (c.realize .source) ∧ Producers.Deriv cs m c := by
  induction t with
  | var look _ =>
    obtain ⟨c, h, hc, eq⟩ := ctx.get look
    exact ⟨c, hc, eq, .var h⟩
  | @lam d a g m b _ t ih =>
    obtain ⟨x, hx, ex⟩ := represents p ok.1
    obtain ⟨y, hy, ey, dy⟩ := ih ok.2 (.cons hx ex ctx)
    exact ⟨.arr x y, .arr hx hy, .arr ex ey, .lam dy⟩
  | app tf tu ihf ihu =>
    obtain ⟨f, hf, ef, df⟩ := ihf ok.1 ctx
    obtain ⟨x, y, rfl, hx, hy, ex, ey⟩ := as_arrow hf ef
    obtain ⟨u, hu, eu, du⟩ := ihu ok.2 ctx
    have equal := coherent p hu hx (eu.sym.trans ex)
    subst u
    exact ⟨y, hy, ey, .app df du⟩
  | @gen k d g m b body ih =>
    obtain ⟨c, hc, eq, deriv⟩ := ih ok (ctx.weakened k)
    exact ⟨.all (frame p k) c, .all hc, .all eq, .gen deriv⟩
  | @inst d g m k b u body hu ih =>
    obtain ⟨c, hc, eq, deriv⟩ := ih ok.1 ctx
    obtain ⟨x, rfl, hx, ex⟩ := as_all hc eq
    obtain ⟨out, hout⟩ := finite_choice (fun j => represents p (ok.2 j))
    have kind : HasKind (kinds .source (world p d)) u k := by rw [source_kinds]; exact hu
    let inst : Producers.Instance (world p d) (frame p k) :=
      ⟨u, kind, out, fun j => (hout j).2⟩
    let y := x.substitute (assign (b := frame p k) out)
    have sub : Conv (instantiate (x.realize .source) u) (y.realize .source) := inst.source_subst x
    exact ⟨y, substituted p hx (fun j => (hout j).1), (inst_congr k ex u).trans sub, .inst deriv inst⟩
  | conv _ eq _ ih =>
    obtain ⟨c, hc, ec, dc⟩ := ih ok ctx
    exact ⟨c, hc, eq.sym.trans ec, dc⟩

/-- The entire Fω trace, a source condition on that trace, and source
declarations suffice to construct one compatible annotated derivation. -/
theorem reconstruct (p : Policy) (t : Trace d g m a) (ok : Admissible p t)
    (hg : ∀ x ∈ g, Fits p d x) :
    ∃ (ctx : List (Code (world p d))) (c : Code (world p d)),
      Context p d g ctx ∧ Canon p d c ∧ Conv a (c.realize .source) ∧ Producers.Deriv ctx m c := by
  obtain ⟨ctx, env⟩ := choose_context hg
  obtain ⟨c, hc, eq, h⟩ := compile t ok env
  exact ⟨ctx, c, env, hc, eq, h⟩

/-- A closed term-variable context allows a literal expected target to be
read off from any canonical presentation of the raw result. -/
theorem closed_at (p : Policy) {d : List Kind} {c : Code (world p d)} (t : Trace d [] m a) (ok : Admissible p t)
    (hc : Canon p d c) (eq : Conv a (c.realize .source)) :
    F1.HasType (kinds .target (world p d)) [] m (c.realize .target) := by
  obtain ⟨x, hx, ex, deriv⟩ := compile t ok Context.nil
  have equal := coherent p hx hc (ex.sym.trans eq)
  subst x
  exact deriv.both.2

/-- The same pure term has an F₁ typing. Every hypothesis besides the actual
Fω proof tree and the chosen source table is a property of raw source types. -/
theorem same_term (p : Policy) (t : Trace d g m a) (ok : Admissible p t)
    (hg : ∀ x ∈ g, Fits p d x) : F1.Typable m := by
  obtain ⟨_, _, _, _, _, proof⟩ := reconstruct p t ok hg
  exact Producers.same_term proof

end FrontierResearch.Lowering.TraceLowering
