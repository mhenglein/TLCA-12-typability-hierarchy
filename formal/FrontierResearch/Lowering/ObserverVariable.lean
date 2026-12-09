import FrontierResearch.Lowering.ObserverPairs
import FrontierResearch.Lowering.SingleObservation

/-! Independent quantification can supply every high instance of this
two-input scheme. Conversely a single variable with the high declaration
cannot take the two fresh independent types, even across implicit rules. -/
namespace FrontierResearch
namespace Lowering
namespace ObserverVariable

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal
open MonomorphicObserver ObserverPairs TraceLowering
open MonomorphicObservation
open Finite
open FiniteClients LocalKinding
open ProducersSyntax

private abbrev unary : Kind := Finite.unaryKind
private abbrev high : Kind := Finite.highKind

abbrev I := MonomorphicObservation.identityConstructor

abbrev D := MonomorphicObservation.doubleArrowConstructor

private def Sbody : Ty :=
  .arr (.app (.var 0) I)
    (.arr (.app (.var 0) D) (.app (.var 0) I))

def S : Ty := .all high Sbody

private def Wbody : Ty :=
  .all .star (.arr (.var 1) (.arr (.var 0) (.var 1)))

def W : Ty := .all .star Wbody

abbrev K := Term.kestrel

theorem I_kind : HasKind [] I unary := by
  exact .abs (.var rfl)

theorem D_kind : HasKind [] D unary := by
  exact .abs (.arr (.var rfl) (.var rfl))

theorem S_kind : HasKind [] S .star := by
  exact .all (.arr
    (.app (.var rfl) (ProducersSyntax.omega_closed I_kind))
    (.arr
      (.app (.var rfl) (ProducersSyntax.omega_closed D_kind))
      (.app (.var rfl) (ProducersSyntax.omega_closed I_kind))))

theorem W_kind : HasKind [] W .star := by
  exact .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

theorem K_S : HasType [] [] K S := by
  apply HasType.gen
  apply HasType.lam
  · exact .app (.var rfl) (ProducersSyntax.omega_closed I_kind)
  apply HasType.lam
  · exact .app (.var rfl) (ProducersSyntax.omega_closed D_kind)
  exact .var rfl (by
    exact .app (.var rfl) (ProducersSyntax.omega_closed I_kind))

theorem K_W : HasType [] [] K W := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (.var rfl)
  apply HasType.lam (.var rfl)
  exact HasType.var (i := 1) rfl (.var rfl)

theorem lookup_S : HasType [.star, .star] [S] (.var 0) S := by
  exact .var rfl (ProducersSyntax.omega_closed S_kind)

theorem lookup_W : HasType [.star, .star] [W] (.var 0) W := by
  exact .var rfl (ProducersSyntax.omega_closed W_kind)

private def used (h : Ty) : Ty :=
  .arr (.app h I) (.arr (.app h D) (.app h I))

private inductive Shape : List Kind → Ty → Prop where
  | source (d : List Kind) : Shape d S
  | used (d : List Kind) (h : Ty) (hk : HasKind d h high) : Shape d (used h)
  | all {d : List Kind} {k : Kind} {b : Ty} : Shape (k :: d) b → Shape d (.all k b)

private abbrev ValidSub (d e : List Kind) (s : Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → HasKind e (s i) k

private theorem valid_lift {q : Kind} {d e : List Kind} {s : Nat → Ty}
    (hs : ValidSub d e s) :
    ValidSub (q :: d) (q :: e) (liftSub s) := by
  intro i k hi
  cases i with
  | zero => exact .var hi
  | succ i => exact ProducersSyntax.omega_rename (hs hi) (fun {_ _} h => h)

private theorem S_sub (s : Nat → Ty) : S.subst s = S := by
  rfl

private theorem Shape.subst (h : Shape d t) {s : Nat → Ty}
    (hs : ValidSub d e s) : Shape e (t.subst s) := by
  induction h generalizing e s with
  | source d => simpa [S_sub] using (Shape.source e)
  | @used d h hk =>
      exact Shape.used e (h.subst s) (LocalKinding.kind_subst hk hs)
  | @all d k b h ih =>
      exact Shape.all (ih (e := k :: e) (s := liftSub s) (valid_lift hs))

private theorem conv_all_body {k j : Kind} {a b : Ty}
    (h : Conv (.all k a) (.all j b)) : k = j ∧ Conv a b := by
  obtain ⟨w, l, r⟩ := convJoin h
  obtain ⟨x, hw, hx⟩ := TraceLowering.star_all l
  obtain ⟨y, hw', hy⟩ := TraceLowering.star_all r
  have roots : Ty.all k x = Ty.all j y := hw.symm.trans hw'
  obtain ⟨rfl, rfl⟩ := Ty.all.inj roots
  exact ⟨rfl, (starToConv hx).trans (starToConv hy).sym⟩

private theorem conv_arr_all_false {a b c : Ty} {k : Kind}
    (h : Conv (.arr a b) (.all k c)) : False := by
  obtain ⟨w, l, r⟩ := convJoin h
  obtain ⟨x, y, hw, _, _⟩ := TraceLowering.star_arrow l
  obtain ⟨z, hw', _⟩ := TraceLowering.star_all r
  have bad : Ty.arr x y = Ty.all k z := hw.symm.trans hw'
  cases bad

private theorem conv_all_arr_false {a b c : Ty} {k : Kind}
    (h : Conv (.all k a) (.arr b c)) : False :=
  conv_arr_all_false h.sym

private abbrev Reach (d : List Kind) (t : Ty) :=
  ∃ u, Shape d u ∧ Conv u t

private theorem one_valid {d : List Kind} {k : Kind} {a : Ty}
    (ha : HasKind d a k) : ValidSub (k :: d) d (oneSub a) := by
  intro i j hi
  cases i with
  | zero => exact (Option.some.inj hi : k = j) ▸ ha
  | succ i => exact .var hi

private theorem inst_reach {d : List Kind} {k : Kind} {b a : Ty}
    (ha : HasKind d a k) (h : Reach d (.all k b)) : Reach d (instantiate b a) := by
  obtain ⟨u, hu, cv⟩ := h
  induction hu with
  | source d' =>
      have parts := conv_all_body (k := high) (a := Sbody) cv
      obtain ⟨rfl, body⟩ := parts
      exact ⟨used a, Shape.used d' a ha, LocalKinding.inst_congr body .refl⟩
  | @used d' h' hk' =>
      exact False.elim (conv_arr_all_false cv)
  | @all d' j c h' ih =>
      have parts := conv_all_body cv
      obtain ⟨rfl, body⟩ := parts
      refine ⟨c.subst (oneSub a), h'.subst (one_valid ha), ?_⟩
      exact LocalKinding.inst_congr body .refl

private theorem no_shape_arrow {d : List Kind} {t : Ty}
    (x : d[1]? = some Kind.star) (y : d[0]? = some Kind.star)
    (h : Shape d t)
    (cv : Conv t (.arr (.var 1) (.arr (.var 0) (.var 1)))) : False := by
  cases h with
  | source =>
      exact conv_all_arr_false cv
  | used _ observer hk =>
      obtain ⟨_, _, root, _, _, left, right⟩ :=
        ObserverPairs.arrow_parts (ObserverPairs.Ordinary.arr .var (.arr .var .var)) cv
      obtain ⟨rfl, rfl⟩ := Ty.arr.inj root
      obtain ⟨_, _, root, _, _, middle, _⟩ :=
        ObserverPairs.arrow_parts (ObserverPairs.Ordinary.arr .var .var) right
      obtain ⟨rfl, rfl⟩ := Ty.arr.inj root
      have clash := (MonomorphicObserver.variables_iff (g := I) (j := D)
        I_kind trivial D_kind ⟨trivial, trivial⟩ x y).mp ⟨observer, hk, left, middle⟩
      cases clash
  | all => exact conv_all_arr_false cv

private theorem S_rename : S.rename Nat.succ = S := by
  rfl

private theorem variable_reach_aux {d : List Kind} {g : List Ty}
    {m : Term} {t : Ty} (h : HasType d g m t) :
    ∀ i, m = .var i → g[i]? = some S → Reach d t := by
  induction h with
  | var lookup hk =>
      intro j hm look
      cases hm
      have eq := Option.some.inj (lookup.symm.trans look)
      cases eq
      exact ⟨S, Shape.source _, .refl⟩
  | lam => intro j hm look; cases hm
  | app => intro j hm look; cases hm
  | gen h ih =>
      intro i hm look
      obtain ⟨u, hu, cv⟩ := ih i hm (by
        rw [List.getElem?_map]
        exact Option.map_eq_some_iff.mpr ⟨S, look, S_rename⟩)
      exact ⟨.all _ u, Shape.all hu, .all cv⟩
  | inst ht ha ih =>
      intro i hm look
      exact inst_reach ha (ih i hm look)
  | conv ht cv hk ih =>
      intro i hm look
      obtain ⟨u, hu, old⟩ := ih i hm look
      exact ⟨u, hu, old.trans cv⟩

/-- The negative result holds for every ambient context and index whose
lookup returns S. Test W at two fresh proper variables in that context. -/
theorem no_exchange_lookup {d : List Kind} {g : List Ty} {i : Nat}
    (look : g[i]? = some S) : ¬ HasType d g (.var i) W := by
  intro claimed
  have fresh := PointwiseSource.under_binder (PointwiseSource.under_binder claimed .star) .star
  have x : HasKind (.star :: .star :: d) (.var 1) .star := .var rfl
  have y : HasKind (.star :: .star :: d) (.var 0) .star := .var rfl
  have atXY := HasType.inst (HasType.inst fresh x) y
  have twice := Finite.map_getElem? (Ty.rename Nat.succ) (Finite.map_getElem? (Ty.rename Nat.succ) look)
  obtain ⟨_, shape, cv⟩ := variable_reach_aux atXY i rfl twice
  exact no_shape_arrow rfl rfl shape cv

theorem no_exchange : ¬ HasType [.star, .star] [S] (.var 0) W :=
  no_exchange_lookup rfl

/-- Any term with the independent declaration can use the observed one
by instantiating its two proper variables at H I and H D. -/
theorem restrict_to_source (h : HasType d g m W) : HasType d g m S := by
  have a : HasKind (high :: d) (.app (.var 0) I) .star := .app (.var rfl) (.abs (.var rfl))
  have b : HasKind (high :: d) (.app (.var 0) D) .star := .app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))
  exact .gen (.inst (.inst (PointwiseSource.under_binder h high) a) b)

/-- Strengthen the argument declaration in any source body, keeping
all of its term syntax, its other assumptions and its result type. -/
theorem strengthen_assumption (h : HasType d (S :: ctx) m a) : HasType d (W :: ctx) m a :=
  SingleObservation.replace_closed_assumption S W rfl rfl
    (fun look => restrict_to_source (.var look (ProducersSyntax.omega_closed W_kind))) h

end ObserverVariable
end Lowering
end FrontierResearch
