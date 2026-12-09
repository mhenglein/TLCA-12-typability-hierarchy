import FrontierResearch.Lowering.GenericTrace
import FrontierResearch.Lowering.Rigid

/-! Source-side agreement for the generic trace checker.

The checker computes a target interface, while Form.source records the
original Fω type represented by that interface. This file proves that a
successful run cannot silently change the source subject type. The proof is
separate from target typing and therefore catches an accidentally captured
input or an unsound family specialization.
-/
namespace FrontierResearch.Lowering.GenericTraceSource

open Problem5 Problem5.Omega OmegaTrace GenericInterface GenericTrace
open FiniteClients LocalKinding LocalProjection LocalColumns ConversionCore ConversionNormal ConversionKeys
open Finite (SlotExpr)
open TransportFamily TransportFamilyRead TransportShape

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

private theorem conv_arrow_right (h : Conv (.arr a b) (.arr c d)) : Conv b d := by
  obtain ⟨w, l, r⟩ := convJoin h
  obtain ⟨x, y, hw, _, hy⟩ := star_arrow l
  obtain ⟨x', y', hw', _, hy'⟩ := star_arrow r
  have roots : Ty.arr x y = Ty.arr x' y' := hw.symm.trans hw'
  obtain ⟨_, rfl⟩ := Ty.arr.inj roots
  exact (starToConv hy).trans (starToConv hy').sym

private theorem conv_all_body (h : Conv (.all k b) (.all j c)) :
    k = j ∧ Conv b c := by
  obtain ⟨w, l, r⟩ := convJoin h
  obtain ⟨x, hw, hx⟩ := star_all l
  obtain ⟨y, hw', hy⟩ := star_all r
  have roots : Ty.all k x = Ty.all j y := hw.symm.trans hw'
  obtain ⟨rfl, rfl⟩ := Ty.all.inj roots
  exact ⟨rfl, (starToConv hx).trans (starToConv hy).sym⟩

private theorem renameDepth_conv (h : Conv a b) (n : Nat) :
    Conv (renameDepth n a) (renameDepth n b) := by
  induction n with
  | zero => exact h
  | succ n ih => exact convRename ih Nat.succ

private theorem fill_conv_at {xs : List Ty} (e : SlotExpr xs) (n : Nat)
    (r s : Fin xs.length → Ty) (h : ∀ i, Conv (r i) (s i)) :
    Conv (fill (atIndex r) n e) (fill (atIndex s) n e) := by
  induction e generalizing n with
  | slot i =>
      simp only [fill, atIndex_eq]
      exact renameDepth_conv (h i) n
  | arr a b ia ib =>
      exact .arr (ia n) (ib n)
  | all b ib =>
      exact .all (ib (n + 1))

private theorem fill_conv {xs : List Ty} (e : SlotExpr xs)
    (r s : Fin xs.length → Ty) (h : ∀ i, Conv (r i) (s i)) :
    Conv (fill (atIndex r) 0 e) (fill (atIndex s) 0 e) :=
  fill_conv_at e 0 r s h

def Align (g : List Ty) (env : List Form) : Prop :=
  ∀ (i : Nat) (a : Ty), g[i]? = some a →
    ∃ c : Form, env[i]? = some c ∧ Conv a c.source

private theorem align_shift {g : List Ty} {env : List Form}
    (h : Align g env) (q : Kind) :
    Align (g.map (Ty.rename Nat.succ)) (env.map Form.shift) := by
  unfold Align at *
  intro i a hi
  rw [List.getElem?_map] at hi
  cases hx : g[i]? with
  | none => simp [hx] at hi
  | some x =>
      simp [hx] at hi
      have hax : Ty.rename Nat.succ x = a := hi
      subst a
      obtain ⟨c, hc, hconv⟩ := h i x hx
      have hc' : (env.map Form.shift)[i]? = some c.shift := by
        rw [List.getElem?_map, hc]
        rfl
      refine ⟨c.shift, hc', ?_⟩
      rw [Form.shift_source]
      exact convRename hconv Nat.succ

private theorem align_cons {g : List Ty} {env : List Form} {a : Ty}
    (h : Align g env) (c : Form) (ha : Conv a c.source) :
    Align (a :: g) (c :: env) := by
  unfold Align at *
  intro i x hi
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero] at hi
      have hxi : x = a := Option.some.inj hi.symm
      subst x
      exact ⟨c, rfl, ha⟩
  | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨z, hz, hc⟩ := h i x hi
      exact ⟨z, by simpa using hz, hc⟩

private theorem align_inspect (d : List Kind) (g : List Ty) :
    Align g (g.map (inspect d)) := by
  unfold Align
  intro i a hi
  cases hx : g[i]? with
  | none => simp [hx] at hi
  | some x =>
      simp [hx] at hi
      have hax : x = a := hi
      subst a
      exact ⟨inspect d x, by rw [List.getElem?_map, hx]; rfl, inspect_source d x⟩

private theorem generalize_source {d : List Kind} {q : Kind} {b : Ty}
    {env : List Form} {m : Term} {child : Unit → Option Form}
    (hk : HasKind d (.all q b) .star)
    (ih : ∀ {c}, child () = some c → Conv b c.source)
    (ok : generalize q env m hk child = some out) :
    Conv (.all q b) out.source := by
  unfold generalize at ok
  cases hr : recover hk with
  | none =>
      simp only [hr] at ok
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .all (ih hc)
  | some z =>
      simp only [hr] at ok
      by_cases hi : introFamily env m z = true
      · simp only [hi, ↓reduceIte, Option.some.injEq] at ok
        cases ok
        have rdEq : (key hk).val = z.source := by
          apply read_sound
          exact hr
        have rd : Conv (key hk).val z.source := rdEq ▸ .refl
        exact (key hk).property.2.trans rd
      · simp only [hi, Bool.not_eq_true, ↓reduceIte] at ok
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .all (ih hc)

private theorem family_instance_source
    {d : List Kind} {q : Kind} {b : Ty} {a : Ty}
    {xs : List Ty} {v : Fin xs.length → Ty} {e : SlotExpr xs}
    (h : Conv (.all q b) (Form.family v e).source)
    (ha : HasKind d a q) :
    Conv (instantiate b a) (instanceForm d a v e).source := by
  change Conv (.all q b) (.all Finite.highKind (body v 0 e)) at h
  obtain ⟨hq', hb⟩ := conv_all_body h
  subst q
  have sub := Rigid.raw_sub hb (oneSub a)
  have shape : Conv (instantiate (body v 0 e) a)
      (fill (atIndex (fun i => Ty.app a (v i))) 0 e) := by
    exact (TransportFamily.shape_instance a v e 0) ▸ .refl
  have rows : ∀ i, Conv (Ty.app a (v i))
      (inspect d (.app a (v i))).source := fun i => inspect_source d _
  have filled := fill_conv e (fun i => Ty.app a (v i))
      (fun i => (inspect d (.app a (v i))).source) rows
  rw [instantiate]
  unfold instanceForm
  rw [fill_source]
  exact sub.trans (shape.trans filled)

private theorem specialize_source {d : List Kind} {q : Kind} {a b : Ty}
    (ha : HasKind d a q) {c : Form}
    (h : Conv (.all q b) c.source)
    (ok : specialize ha c = some out) :
    Conv (instantiate b a) out.source := by
  cases c with
  | atom original image => contradiction
  | arr dom cod => contradiction
  | all k body =>
      simp only [GenericTrace.specialize] at ok
      split at ok
      next eq =>
        cases eq
        cases ok
        obtain ⟨hq, hb⟩ := conv_all_body h
        rw [instantiate, Form.source_sub]
        exact Rigid.raw_sub hb (oneSub a)
      next => contradiction
  | family v e =>
      simp only [GenericTrace.specialize] at ok
      split at ok
      next eq =>
        cases ok
        exact family_instance_source h ha
      next => contradiction

theorem run_source (t : Trace d g m a) (hg : Align g env)
    (ok : run t env = some out) : Conv a out.source := by
  induction t generalizing env out with
  | @var _ i _ _ look _ =>
      obtain ⟨c, hc, hs⟩ := hg i _ look
      have same : c = out := by
        change env[i]? = some out at ok
        rw [hc] at ok
        exact Option.some.inj ok
      exact same ▸ hs
  | lam ha t ih =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .arr (ofKind_source ha) (ih (align_cons hg (ofKind ha) (ofKind_source ha)) hc)
  | app f u ihf ihu =>
      obtain ⟨fn, hf, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨arg, hu, happ⟩ := Option.bind_eq_some_iff.mp rest
      cases fn with
      | atom => contradiction
      | all => contradiction
      | family => contradiction
      | arr dom cod =>
          simp only [applyForms] at happ
          split at happ
          next eq =>
              cases happ
              have hf' := ihf hg hf
              have hu' := ihu hg hu
              exact conv_arrow_right hf'
          next => contradiction
  | @gen q d m b g t ih =>
      have childAlign := align_shift hg q
      have childSource : ∀ {c}, run t (env.map Form.shift) = some c → Conv b c.source :=
        fun hc => ih childAlign hc
      exact generalize_source (.all (proper t.typing)) childSource ok
  | inst t ha ih =>
      obtain ⟨c, hc, hspec⟩ := Option.bind_eq_some_iff.mp ok
      exact specialize_source ha (ih hg hc) hspec
  | conv t eq hb ih =>
      exact eq.sym.trans (ih hg ok)

theorem check_source (t : Trace d g m a) (ok : check t = some out) :
    Conv a out.source :=
  run_source t (align_inspect d g) ok

end FrontierResearch.Lowering.GenericTraceSource
