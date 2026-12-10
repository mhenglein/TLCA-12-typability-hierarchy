import FrontierResearch.Lowering.IdentityDomainPrefix
import FrontierResearch.Lowering.IdentityHighResult

/-! A closed source declaration may be converted before its outer binders
are read. Both branches of the result-kind test apply to the original type. -/
namespace FrontierResearch.Lowering.IdentityDomainClass

open Problem5 Problem5.Omega OpenObservations IdentityDomain IdentityDomainPrefix
open IdentityHighResult PrefixObstruction

private theorem wrap_append (l r : List Kind) (b : Ty) : Wrap (l ++ r) b = Wrap l (Wrap r b) := by
  induction l with
  | nil => rfl
  | cons k l ih => exact congrArg (Ty.all k) ih

private theorem as_wrap (ks : List Kind) (b : Ty) : quantify ks b = Wrap ks.reverse b := by
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih => simpa only [quantify, List.reverse_cons, wrap_append, Wrap] using ih (.all k b)

private theorem prefix_first (qs : List Kind) (ok : ExactLookup.lowPrefix (quantify qs b) = true) :
    (∀ q ∈ qs, F1.FirstKind q) ∧ ExactLookup.lowPrefix b = true := by
  induction qs generalizing b with
  | nil => exact ⟨by simp, ok⟩
  | cons k ks ih =>
    obtain ⟨tail, h⟩ := ih (b := .all k b) ok
    obtain ⟨hk, hb⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_, hb⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨hk⟩
    · exact tail _ rest

/-- A high result binder persists in every Ω lookup. Such a source has
no first-order demand, even in an unrelated target kind context. -/
theorem no_low_demand (ks qs : List Kind)
    (high : ¬ ∀ q ∈ qs, F1.FirstKind q) (shape : Conv a (quantify ks (.arr u (quantify qs b))))
    (use : HasType d g (.var i) t) (slot : g[i]? = some a) : ¬ F1.HasKind e t .star := by
  have bad : Bad (quantify qs b) := by
    apply bad_of_lowPrefix
    cases ok : ExactLookup.lowPrefix (quantify qs b) with
    | false => rfl
    | true => exact (high (prefix_first qs ok).1).elim
  have marker : ArrowHigh a := ⟨ks.reverse, u, quantify qs b, as_wrap ks _ ▸ shape, bad⟩
  have kept := normal_arrowHigh (LookupNormalForm.of_hasType use rfl slot) marker
  exact fun kt => f1_not_arrowHigh kt kept

/-- For every closed identity declaration with non-universal opened domain,
choose one first-order replacement before seeing any clients. When a high
result binder occurs, the source has no first-order demands. Otherwise the
padded scheme recovers the original declaration and serves every client. -/
theorem shared (ks qs : List Kind) (src : HasType [] [] Term.identity a)
    (kind : HasKind [] (quantify ks (.arr u (quantify qs b))) .star)
    (shape : Conv a (quantify ks (.arr u (quantify qs b))))
    (dom : NoUniversal u) (body : NoUniversal b) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ {d : List Kind} {t : Ty},
      F1.FirstContext d → F1.HasKind d t .star →
      HasType d [a] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  by_cases first : ∀ q ∈ qs, F1.FirstKind q
  · have normalized := HasType.conv src shape kind
    have base : HasType [] [quantify ks (.arr u (quantify qs b))] (.var 0) a :=
      .conv (.var rfl kind) shape.sym (LocalKinding.proper src)
    have solved := all_clients ks qs first normalized dom body
    refine ⟨padded qs, solved.1, ?_⟩
    intro d t ctx kt use
    exact solved.2 ctx kt (replace_from_closed kind base use)
  · refine ⟨Rigid.unitTy, F1.polymorphicIdentity, ?_⟩
    intro d t _ kt use
    exact (no_low_demand ks qs first shape use rfl kt).elim

/-- Close two adjacent lists of universal binders in de Bruijn context order. -/
theorem quantify_append (l r : List Kind) (b : Ty) :
    quantify (l ++ r) b = quantify r (quantify l b) := by
  induction l generalizing b with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem normal_no (n : ConversionNormal.BetaNormal b) (head : ∀ q u, b ≠ .all q u) :
    NoUniversal b := by
  intro q u cv
  obtain ⟨z, l, r⟩ := ConversionCore.convJoin cv
  obtain rfl := ConversionNormal.normalStarEq n l
  obtain ⟨u', eq, _⟩ := TraceLowering.star_all r
  exact head q u' eq

/-- Open all the leading universals of a proper normal type, retaining the
ambient context and the fact that the residual body cannot expose another. -/
theorem strip (kt : HasKind d t .star) (nt : ConversionNormal.BetaNormal t) :
    ∃ ks b, t = quantify ks b ∧ HasKind (ks ++ d) b .star ∧
      ConversionNormal.BetaNormal b ∧ NoUniversal b := by
  induction t generalizing d with
  | all q b ih =>
    cases kt with | all kb =>
      cases nt with | all nb =>
        obtain ⟨ks, c, eq, kc, nc, stop⟩ := ih kb nb
        exact ⟨ks ++ [q], c, by rw [quantify_append, ← eq]; rfl,
          by simpa [List.append_assoc] using kc, nc, stop⟩
  | var | app | arr =>
    exact ⟨[], _, rfl, kt, nt, normal_no nt (by intros _ _ bad; cases bad)⟩
  | abs => cases kt

/-- Every counterexample to uniform identity sharing must have an actual
universal at the head of the domain of its first arrow in β-normal form.
The original source declaration need not be normalized or annotated. -/
theorem remaining_domain (src : HasType [] [] Term.identity a)
    (fails : ¬ ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ {d : List Kind} {t : Ty},
      F1.FirstContext d → F1.HasKind d t .star → HasType d [a] (.var 0) t →
      F1.HasType d [p] (.var 0) t) :
    ∃ ks q u r, Conv a (quantify ks (.arr (.all q u) r)) ∧
      ConversionNormal.BetaNormal (quantify ks (.arr (.all q u) r)) := by
  let n := ConversionKeys.key (LocalKinding.proper src)
  have kn := LocalKinding.key_kind (LocalKinding.proper src)
  obtain ⟨ks, core, shape, kc, nc, stop⟩ := strip kn n.property.1
  have opened := open_prefix (shape ▸ HasType.conv src n.property.2 kn)
  obtain ⟨u, r, rfl⟩ | ⟨q, x, rfl⟩ := NormalInversion.lambda_normal_shape opened nc
  · have whole : Conv a (quantify ks (.arr u r)) := shape ▸ n.property.2
    have normal : ConversionNormal.BetaNormal (quantify ks (.arr u r)) := shape ▸ n.property.1
    cases nc with | arr nd nr =>
      have domainAll : ∃ q x, u = .all q x := by
        apply Classical.byContradiction
        intro missing
        have dom := normal_no nd (fun q x eq => missing ⟨q, x, eq⟩)
        obtain ⟨qs, b, eq, _, _, body⟩ := strip (LocalTrace.right kc) nr
        cases eq
        exact fails (shared ks qs src (shape ▸ kn) whole dom body)
      obtain ⟨q,x,rfl⟩ := domainAll
      exact ⟨ks, q, x, r, whole, normal⟩
  · exact (stop q x .refl).elim

/-- A source actually inhabited by the identity, with one high result binder
and a nontrivial Ω lookup. No exact F₁ demand exists at this declaration. -/
theorem high_identity_control :
    let a := Ty.all .star (.arr (.var 0) (.all Rigid.high (.var 1)))
    let t := Ty.arr Rigid.unitTy (.all Rigid.high Rigid.unitTy)
    HasType [] [] Term.identity a ∧ HasType [] [a] (.var 0) t ∧
    ∀ {d e : List Kind} {s : Ty}, HasType d [a] (.var 0) s → ¬ F1.HasKind e s .star := by
  dsimp only
  have h : HasType [] [] Term.identity (.all .star (.arr (.var 0) (.all Rigid.high (.var 1)))) :=
    .gen (.lam (.var rfl) (.gen (.var rfl (.var rfl))))
  refine ⟨h, .inst (.var rfl (LocalKinding.proper h)) (.all (.arr (.var rfl) (.var rfl))), ?_⟩
  intro d e s use
  apply no_low_demand [.star] [Rigid.high] (a := .all .star (.arr (.var 0) (.all Rigid.high (.var 1))))
    (u := .var 0) (b := .var 1) _ .refl use rfl
  intro good
  exact F1.not_firstKind_order_two (good _ (.head _))

end FrontierResearch.Lowering.IdentityDomainClass
