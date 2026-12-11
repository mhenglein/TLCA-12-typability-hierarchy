import FrontierResearch.Lowering.FiniteObservationDecoder
import FrontierResearch.Lowering.ObserverPairs
import FrontierResearch.Lowering.StateTransition

/-! A single packed result already defeats one-point decoding.

The high observer below returns F A → F B. The identity and diagonal
unary constructors therefore produce two arrow types with different internal
shapes. We prove that no closed unary decoder can recover both results from
one observation F S, even when S is selected after the observer is known.
-/
namespace FrontierResearch.Lowering.PackedObservation

open Problem5 Problem5.Omega
open ConversionNormal ConversionKeys LocalKinding LocalSubstitution
open UnaryProbe GenericInterfaceSelectors

private abbrev A : Ty := Rigid.unitTy
private abbrev B : Ty := Ty.all .star Rigid.unitTy

private theorem kindA : HasKind [] A .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kindB : HasKind [] B .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

private theorem normalA : BetaNormal A :=
  .all (.arr .var .var)

private theorem normalB : BetaNormal B :=
  .all (.all (.arr .var .var))

private theorem distinctAB : ¬ Conv A B := by
  intro eq
  exact (by decide : A ≠ B) (ObserverPairs.same_normal normalA normalB eq)

private abbrev packed : Ty :=
  Ty.abs Finite.unaryKind (.arr
    (.app (.var 0) (A.rename Nat.succ))
    (.app (.var 0) (B.rename Nat.succ)))

theorem packed_kind : HasKind [] packed Finite.highKind := by
  apply HasKind.abs
  have hf : HasKind [Finite.unaryKind] (.var 0) Finite.unaryKind := .var rfl
  exact .arr
    (.app hf (ProducersSyntax.omega_rename kindA (fun h => h)))
    (.app hf (ProducersSyntax.omega_rename kindB (fun h => h)))

theorem packed_observations :
    Conv (.app packed idInput) (.arr A B) ∧
    Conv (.app packed arrowInput)
      (.arr (.arr A A) (.arr B B)) := by
  have app (t : Ty) : Conv (.app packed t)
      (.arr (.app t A) (.app t B)) := by
    have h : Conv (instantiate
        (.arr (.app (.var 0) (A.rename Nat.succ))
          (.app (.var 0) (B.rename Nat.succ))) t)
        (.arr (.app t A) (.app t B)) := by
      change Conv
        (.arr (.app t ((A.rename Nat.succ).subst (FiniteClients.oneSub t)))
          (.app t ((B.rename Nat.succ).subst (FiniteClients.oneSub t))))
        _
      rw [StateTransition.drop_rename, StateTransition.drop_rename]
      exact .refl
    change Conv
      (.app (Ty.abs Finite.unaryKind
        (.arr (.app (.var 0) (A.rename Nat.succ))
          (.app (.var 0) (B.rename Nat.succ)))) t)
      (.arr (.app t A) (.app t B))
    exact (Conv.beta (k := Finite.unaryKind)).trans h
  constructor
  · exact (app idInput).trans (Conv.arr .beta .beta)
  · exact (app arrowInput).trans (Conv.arr .beta .beta)

private theorem oneProper : ProperOnly [.star] := by
  intro i k h
  cases i with
  | zero => exact (Option.some.inj h).symm
  | succ i => simp at h

private theorem decoder_body
    {D S : Ty} (hd : HasKind [] D Finite.unaryKind)
    (hs : HasKind [] S .star)
    (first : Conv (.app D (.app idInput S)) (.arr A B))
    (second : Conv (.app D (.app arrowInput S))
      (.arr (.arr A A) (.arr B B))) :
    False := by
  let d0 := (ConversionKeys.key hd).val
  let s0 := (ConversionKeys.key hs).val
  have nd : BetaNormal d0 := (ConversionKeys.key hd).property.1
  have ns : BetaNormal s0 := (ConversionKeys.key hs).property.1
  have ds : Conv D d0 := (ConversionKeys.key hd).property.2
  have ss : Conv S s0 := (ConversionKeys.key hs).property.2
  obtain ⟨body,body_eq,body_kind,body_normal⟩ :=
    FiniteObservationDecoder.normal_body 1 (LocalKinding.key_kind hd) nd
  have d_body : Conv D (.abs .star body) := by
    have c : Conv d0 (GenericInterfaceSelectors.abstractArgs 1 body) :=
      body_eq ▸ .refl
    exact ds.trans (by simpa only [GenericInterfaceSelectors.abstractArgs] using c)
  have eval (z : Ty) : Conv (.app D z) (instantiate body z) :=
    (Conv.app d_body .refl).trans .beta
  have first' : Conv (.app D S) (.arr A B) :=
    have inner : Conv (.app D (.app idInput S)) (.app D S) :=
      .app .refl .beta
    inner.sym.trans first
  have second' : Conv (.app D (.arr S S))
      (.arr (.arr A A) (.arr B B)) :=
    have inner : Conv (.app D (.app arrowInput S)) (.app D (.arr S S)) :=
      .app .refl .beta
    inner.sym.trans second
  have first0 : Conv (.app D s0) (.arr A B) :=
    (Conv.app .refl ss.sym).trans first'
  have second0 : Conv (.app D (.arr s0 s0))
      (.arr (.arr A A) (.arr B B)) :=
    (Conv.app .refl (.arr ss.sym ss.sym)).trans second'
  have first_body : Conv (instantiate body s0) (.arr A B) :=
    (eval s0).sym.trans first0
  have second_body : Conv (instantiate body (.arr s0 s0))
      (.arr (.arr A A) (.arr B B)) :=
    (eval (.arr s0 s0)).sym.trans second0
  have inst_normal (z : Ty) (hz : BetaNormal z) :
      BetaNormal (instantiate body z) :=
    LocalSubstitution.proper_inst_normal body_kind body_normal hz
  have first_eq : instantiate body s0 = .arr A B :=
    ObserverPairs.same_normal (inst_normal s0 ns) (.arr normalA normalB) first_body
  have second_eq : instantiate body (.arr s0 s0) =
      .arr (.arr A A) (.arr B B) :=
    ObserverPairs.same_normal
      (inst_normal (.arr s0 s0) (.arr ns ns))
      (.arr (.arr normalA normalA) (.arr normalB normalB)) second_body
  rcases UnaryProbe.proper_head oneProper body_kind body_normal with
    ⟨i,look,rfl⟩ | ⟨l,r,rfl⟩ | ⟨k,b,rfl⟩
  · cases i with
    | zero =>
        have first_var : s0 = .arr A B := by
          simpa only [instantiate, Ty.subst] using first_eq
        have second_var : Ty.arr s0 s0 = .arr (.arr A A) (.arr B B) := by
          simpa only [instantiate, Ty.subst] using second_eq
        obtain ⟨left,_right⟩ := Ty.arr.inj second_var
        have equalAB : A = B := (Ty.arr.inj (first_var.symm.trans left)).2.symm
        exact distinctAB (equalAB ▸ .refl)
    | succ i => simp at look
  · cases body_kind with
    | arr hl hr =>
        have first_parts := Ty.arr.inj first_eq
        have second_parts := Ty.arr.inj second_eq
        have left_first : instantiate l s0 = A := first_parts.1
        have right_first : instantiate r s0 = B := first_parts.2
        have left_second : instantiate l (.arr s0 s0) = .arr A A :=
          second_parts.1
        have right_second : instantiate r (.arr s0 s0) = .arr B B :=
          second_parts.2
        have left_kind : HasKind [] (.abs .star l) Finite.unaryKind :=
          .abs hl
        have right_kind : HasKind [] (.abs .star r) Finite.unaryKind :=
          .abs hr
        have left_first_out :
            Conv (.app (.abs .star l) s0) A :=
          (Conv.beta (k := .star)).trans (left_first ▸ .refl)
        have left_second_out :
            Conv (.app (.abs .star l) (.arr s0 s0)) (.arr A A) :=
          (Conv.beta (k := .star)).trans (left_second ▸ .refl)
        have right_first_out :
            Conv (.app (.abs .star r) s0) B :=
          (Conv.beta (k := .star)).trans (right_first ▸ .refl)
        have right_second_out :
            Conv (.app (.abs .star r) (.arr s0 s0)) (.arr B B) :=
          (Conv.beta (k := .star)).trans (right_second ▸ .refl)
        have left_id := UnaryProbe.mixed_outputs_identity left_kind
          left_first_out left_second_out
        have right_id := UnaryProbe.mixed_outputs_identity right_kind
          right_first_out right_second_out
        have left_at : Conv A s0 := by
          have h : Conv (instantiate l s0) s0 :=
            (Conv.beta (k := .star)).sym.trans
              ((Conv.app left_id (Conv.refl (a := s0))).trans
                (Conv.beta (k := .star)))
          exact left_first ▸ h
        have right_at : Conv B s0 := by
          have h : Conv (instantiate r s0) s0 :=
            (Conv.beta (k := .star)).sym.trans
              ((Conv.app right_id (Conv.refl (a := s0))).trans
                (Conv.beta (k := .star)))
          exact right_first ▸ h
        exact distinctAB (left_at.trans right_at.sym)
  · exact (UnaryProbe.arrow_ne_all second_body.sym).elim

theorem no_single_packed_decoder :
    ¬ ∃ D S, HasKind [] D Finite.unaryKind ∧ HasKind [] S .star ∧
      Conv (.app D (.app idInput S)) (.arr A B) ∧
      Conv (.app D (.app arrowInput S))
        (.arr (.arr A A) (.arr B B)) := by
  rintro ⟨D,S,hd,hs,first,second⟩
  exact decoder_body hd hs first second

end FrontierResearch.Lowering.PackedObservation
