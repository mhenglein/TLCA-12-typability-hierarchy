import FrontierResearch.Lowering.DomainProbe

/-! Two individually inhabited, incompatible requests on the very same
operand that computes a free head. Even a higher-order declaration
cannot combine this particular pair. -/
namespace FrontierResearch.Lowering.FreeHeadConflict
open Problem5 Problem5.Omega CallDichotomy DomainProbe FreeHeadLowering

private def direct (a _ : Ty) := ∃ u v, Conv (.arr u v) a
private def delayed (a _ : Ty) := ∃ k t, Conv (.all k t) a

private theorem direct_ok : Stable direct := by
  constructor
  · rintro a b ⟨x,y,h⟩ s
    exact ⟨_,_,Rigid.raw_sub h s⟩
  · rintro a b x y ⟨u,v,h⟩ cv _
    exact ⟨_,_,h.trans cv⟩

private theorem delayed_ok : Stable delayed := by
  constructor
  · rintro a b ⟨k,t,h⟩ s
    exact ⟨_,_,Rigid.raw_sub h s⟩
  · rintro a b x y ⟨k,t,h⟩ cv _
    exact ⟨_,_,h.trans cv⟩

/-- Once a domain has an arrow under its own prefix, the first symbol
of that domain cannot be chosen independently by the two clients. -/
private theorem split (shape : Form nested p) : Form direct p ∨ Form delayed p := by
  induction shape with
  | arrow inner cv =>
    cases inner with
    | arrow _ left => exact .inl (.arrow ⟨_,_,left⟩ cv)
    | all _ left => exact .inr (.arrow ⟨_,_,left⟩ cv)
  | all _ cv ih => exact ih.imp (fun h => .all h cv) (fun h => .all h cv)

/-- J(X) = ∀Y.X→X adds one unused binder to the plain identity type. -/
private abbrev J (x : Ty) := Ty.all .star (.arr (x.rename Nat.succ) (x.rename Nat.succ))
private abbrev K (x : Ty) := J (J x)

/-- The second request differs from P only by unused inner binders. -/
def Q := Ty.all .star (.arr (K (.var 0)) (K (.var 0)))

private theorem kq : F1.HasKind d Q .star := by
  have inner : F1.HasKind (.star :: .star :: d) (J (.var 1)) .star :=
    .all (.arr (.var rfl) (.var rfl))
  have outer : F1.HasKind (.star :: d) (K (.var 0)) .star := .all (.arr inner inner)
  exact .all (.arr outer outer)

private theorem d_at_q : F1.HasType [] g probe Q := by
  have k : F1.HasKind [.star] (.var 0) .star := .var rfl
  have j : F1.HasKind [.star] (J (.var 0)) .star := .all (.arr (.var rfl) (.var rfl))
  have a : F1.HasKind [.star] (K (.var 0)) .star :=
    .all (.arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl))))
  let env := K (.var 0) :: g.map (Ty.rename Nat.succ)
  have x : F1.HasType [.star] env (.var 0) (K (.var 0)) := .var rfl a
  have f : F1.HasType [.star] env (.var 0) (.arr (J (.var 0)) (J (.var 0))) := .inst x k
  have i : F1.HasType [.star] env Term.identity (J (.var 0)) :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .gen (.lam a (.app (.lam j (.var rfl a)) (.app f i)))

private theorem g_at_q : F1.HasType [] g guard (.arr Q Q) := by
  have x : F1.HasType [] (Q :: g) (.var 0) Q := .var rfl kq
  have k : F1.HasKind [] bottom .star := .all (.var rfl)
  have j : F1.HasKind [] (J bottom) .star :=
    .all (.arr (.all (.var rfl)) (.all (.var rfl)))
  have op := F1.HasType.inst x j
  have value := F1.HasType.inst x k
  have arg := VacuousPrefix.add [.star] ⟨inferInstance,trivial⟩ value
  have xx := F1.HasType.app op arg
  exact .lam kq (.app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl kq)) xx)

theorem padded : F1.HasType [] [bottom] subject Q := by
  have f : F1.HasType [] [.arr Q Q,bottom] (.var 0) (.arr Q Q) := .var rfl (.arr kq kq)
  have z : F1.HasType [] [.arr Q Q,bottom] (.var 1) bottom := .var rfl (.all (.var rfl))
  exact .app (.lam (.arr kq kq) (.app f
    (.app (.inst z (.arr kq kq)) (.app f d_at_q)))) g_at_q

/-- The kind context and the declarations of the free variables of N
may change. Both users must read the same p. -/
theorem incompatible (prod : HasType d g subject p) (wf : ∀ t ∈ g, HasKind d t .star)
    (one : HasType e [p] (.var 0) P) (two : HasType e' [p] (.var 0) Q) : False := by
  rcases split (DomainProbe.result prod wf) with start | later
  · have h := start.lookup direct_ok rfl two
    have body : Form direct (.arr (K (.var 0)) (K (.var 0))) := strip [.star] h
    obtain ⟨_,_,cv⟩ := body.ends direct_ok
    exact NormalInversion.arrow_not_all cv
  · have h := later.lookup delayed_ok rfl one
    let a := Ty.arr (.var 0) (.var 0)
    have body : Form delayed (.arr (.arr a a) (.arr a a)) := strip [.star] h
    obtain ⟨_,_,cv⟩ := body.ends delayed_ok
    exact NormalInversion.arrow_not_all cv.sym

theorem conflict :
    F1.HasType [] (CriticalDemands.context 1) subject P ∧
    F1.HasType [] (CriticalDemands.context 1) subject Q ∧
    ¬ CriticalDemands.Common 1 subject [P,Q] := by
  refine ⟨positive,padded,?_⟩
  rintro ⟨p,prod,read⟩
  have wf : ∀ t ∈ [bottom], HasKind [] t .star := by
    simpa using (show HasKind [] bottom .star from .all (.var rfl))
  exact incompatible (F1.Embedding.hasType_embed prod) wf
    (F1.Embedding.hasType_embed (read P (by simp))) (F1.Embedding.hasType_embed (read Q (by simp)))

end FrontierResearch.Lowering.FreeHeadConflict
