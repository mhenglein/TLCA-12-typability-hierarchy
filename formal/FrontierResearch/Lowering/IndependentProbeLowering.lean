import FrontierResearch.Lowering.ProbeAgreement

/-! Complete lowering for the independently quantified unary application. -/
namespace FrontierResearch.Lowering.IndependentProbeLowering

open Problem5 Problem5.Omega OpenObservations
open IndependentProbes (source Matches Orientation declaration lookup_of_aligned source_congr)

/-- The exact alternatives in the source context. Each constructor records
the type choices needed to build a derivation of the original E. -/
inductive Fits (ctx : List Kind) (a b c d p q x z : Ty) : Prop where
  | equalResult (eq : Conv x z)
  | operatorComposes {j k : Ty} (hj : HasKind ctx j Rigid.unary) (hk : HasKind ctx k Rigid.unary)
      (ac : Conv (.app k a) c) (bd : Conv (.app k b) d)
      (px : Conv (.app j (.app k p)) x) (qz : Conv (.app j (.app k q)) z)
  | operandComposes {j k : Ty} (hj : HasKind ctx j Rigid.unary) (hk : HasKind ctx k Rigid.unary)
      (ca : Conv (.app k c) a) (db : Conv (.app k d) b)
      (px : Conv (.app j p) x) (qz : Conv (.app j q) z)

private abbrev constant (t : Ty) := Ty.abs .star (t.rename Nat.succ)

private theorem constant_at (t s : Ty) : Conv (.app (constant t) s) t := by
  have h : Conv (.app (constant t) s) (instantiate (t.rename Nat.succ) s) := .beta
  change Conv _ ((t.rename Nat.succ).subst (FiniteClients.oneSub s)) at h
  rwa [StateTransition.drop_rename] at h

private theorem fits_of_matches (ks : HasKind ctx (source a b c d p q x z) .star)
    (matched : Matches ctx a b c d p q x z) : Fits ctx a b c d p q x z := by
  by_cases equal : Conv x z
  · exact .equalResult equal
  obtain ⟨kg',ky',kg,ky,ac,bd,px,qz⟩ := matched
  obtain ⟨ha,hb,hc,hd,hp,hq,_,_⟩ := IndependentProbes.kinds ks
  have sep : ¬ Conv (.app kg' p) (.app kg' q) := fun eq => equal (px.sym.trans (eq.trans qz))
  by_cases same : Conv (.app kg' a) (.app kg' b)
  · have ab := (UnaryRigidity.nonconstant_iff_inputs kg sep ha hb).mp same
    have kk : HasKind ctx (constant a) Rigid.unary :=
      .abs (ProducersSyntax.omega_rename ha (fun h => by simpa using h))
    exact .operandComposes kg kk (constant_at a c) ((constant_at a d).trans ab) px qz
  rcases ProbeAgreement.graphs kg ky ha hb hc hd ac bd same with ⟨k,kk,act,rows⟩ | ⟨k,kk,_,rows⟩
  · exact .operatorComposes ky kk ((rows ha hc).mp ac) ((rows hb hd).mp bd)
      ((act hp).sym.trans px) ((act hq).sym.trans qz)
  · exact .operandComposes kg kk ((rows hc ha).mp ac.sym) ((rows hd hb).mp bd.sym) px qz

/-- None selects the constant-result declaration. The other two choices
select which variable receives a composition. -/
def lowDeclaration : Option Orientation → Ty
  | none => ConstantConstructorJoin.declaration
  | some dir => declaration dir

theorem supplier (choice : Option Orientation) :
    F1.HasType [] [] (F1.Q010.numeral 1) (lowDeclaration choice) := by
  cases choice with
  | none => exact ConstantConstructorJoin.supplier
  | some dir => exact IndependentProbes.supplier dir

private theorem lookup_of_fit (ks : HasKind outer (source a b c d p q x z) .star)
    (fit : Fits outer a b c d p q x z) :
    ∃ choice, HasType [] [lowDeclaration choice] (.var 0) (quantify outer (source a b c d p q x z)) := by
  obtain ⟨ha,hb,hc,hd,hp,hq,hx,_⟩ := IndependentProbes.kinds ks
  cases fit with
  | equalResult eq =>
    refine ⟨none,HasType.conv (ConstantConstructorJoin.original_lookup ha hb hc hd hp hq hx)
      (quantify_conv outer ?_) (quantify_kind ks)⟩
    exact source_congr .refl .refl .refl .refl .refl .refl .refl eq
  | operatorComposes hj hk ac bd px qz =>
    exact ⟨some .operatorComposes,lookup_of_aligned .operatorComposes ha hb hp hq hj hk ks
      (source_congr .refl .refl ac bd .refl .refl px qz)⟩
  | operandComposes hj hk ca db px qz =>
    exact ⟨some .operandComposes,lookup_of_aligned .operandComposes hc hd hp hq hj hk ks
      (source_congr ca db .refl .refl .refl .refl px qz)⟩

/-- The three alternatives are necessary and sufficient in every original
kind context. An input to this equivalence is a proper interface type. -/
theorem source_iff (ks : HasKind ctx (source a b c d p q x z) .star) :
    HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z) ↔ Fits ctx a b c d p q x z := by
  constructor
  · intro src
    exact fits_of_matches ks (IndependentProbes.observations src)
  · intro fit
    obtain ⟨choice,h⟩ := lookup_of_fit ks fit
    exact open_prefix (ApplicationDependency.of_lookup (supplier choice) h).1

/-- One of three fixed F₁ declarations covers every actual proper first-order
caller of the source. The source typing alone determines a valid choice.
Outer kinds are unrestricted. Callers may have distinct first-order contexts. -/
theorem three_fixed (src : HasType [] [] (F1.Q010.numeral 1)
    (quantify outer (source a b c d p q x z))) :
    ∃ choice : Option Orientation, F1.HasType [] [] (F1.Q010.numeral 1) (lowDeclaration choice) ∧
      ∀ {ctx t}, F1.FirstContext ctx → F1.HasKind ctx t .star →
        HasType ctx [quantify outer (source a b c d p q x z)] (.var 0) t →
        F1.HasType ctx [lowDeclaration choice] (.var 0) t := by
  have opened := open_prefix src
  have ks := LocalKinding.proper opened
  obtain ⟨choice,look⟩ := lookup_of_fit ks ((source_iff ks).mp opened)
  exact ⟨choice,supplier choice,(ApplicationDependency.of_lookup (supplier choice) look).2⟩

end FrontierResearch.Lowering.IndependentProbeLowering
