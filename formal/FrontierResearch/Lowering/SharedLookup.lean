import FrontierResearch.Lowering.SingleObservation
import FrontierResearch.Lowering.IdentityLookup

/-! Choose one first-order declaration for a supplier and its clients. The
choice can serve an unbounded set of exact first-order requests. -/
namespace FrontierResearch.Lowering.SharedLookup

open Problem5 Problem5.Omega OmegaTrace LocalReduction ExactLookup
open LocalKinding LocalProjection

/-- Project A once. The same result types the supplier and supports every
first-order variable demand obtainable from A. All choices precede the demand. -/
theorem common_projection (ctx : F1.FirstContext d) (wf : SubjectPreservation.WellFormed d g)
    (ka : HasKind d a .star) (ok : prefixOK ka = true) (supplier : Ordinary d g m a) :
    F1.HasKind d (project ka) .star ∧ F1.HasType d g m (project ka) ∧
      ∀ {t}, F1.HasKind d t .star → HasType d [a] (.var 0) t →
        F1.HasType d [project ka] (.var 0) t := by
  have kp := project_kind ka
  rw [context_cut ctx] at kp
  refine ⟨kp,supplier.project_typing ctx wf ka,?_⟩
  intro t kt source
  obtain ⟨v,good⟩ := variable_prefix_replay source rfl ka ok
  have low := LocalTrace.lower v (LocalClasses.covered_accepts v (firstOnly_covered v good))
    (LocalTrace.Env.cons ka .nil)
  rw [context_cut ctx,LocalClasses.project_first kt] at low
  exact .conv low (ConversionReflection.key_in_f1 kt).sym kt

/-- On the normal form of an identity's type, skip outer generalizations.
The body lookup at D → R needs no instantiation when D = R. Otherwise use
the uniform prefix test on D. -/
def bodyOK : Ty → Bool
  | .all _ b => bodyOK b
  | .arr a b => (a == b) || lowPrefix a
  | _ => false

def supplierOK (ka : HasKind d a .star) : Bool := bodyOK (ConversionKeys.key ka).val

private theorem ordinary_normal (t : Ty) (kt : HasKind d t .star)
    (normal : ConversionNormal.BetaNormal t)
    (src : HasType d g Term.identity t) (ok : bodyOK t = true)
    (wf : ∀ x ∈ g, HasKind d x .star) : Ordinary d g Term.identity t := by
  induction t generalizing d g with
  | all k b ih =>
    have nb : ConversionNormal.BetaNormal b := by cases normal; assumption
    have shifted : ∀ x ∈ g.map (Ty.rename Nat.succ), HasKind (k :: d) x .star := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ProducersSyntax.omega_rename (wf y hy) (fun {_ _} look => look)
    obtain ⟨v,hv⟩ := ih (LocalTrace.unAll kt) nb (NormalInversion.lambda_all src) ok shifted
    exact ⟨.gen v,hv⟩
  | arr a b _ _ =>
    have ka := LocalTrace.left kt
    rcases Bool.or_eq_true_iff.mp ok with eq | prefixLow
    · have same : a = b := beq_iff_eq.mp eq
      subst b
      exact ⟨.lam ka (.var rfl ka),rfl⟩
    · have na : ConversionNormal.BetaNormal a := by cases normal; assumption
      have low : prefixOK ka = true := by
        unfold prefixOK
        rw [key_of_normal ka na .refl]
        exact prefixLow
      have inner := IdentityLookup.body_lookup src wf ka (LocalTrace.right kt)
      obtain ⟨v,hv⟩ := variable_prefix_replay inner (by rfl) ka low
      exact ⟨.lam ka v,hv⟩
  | _ => cases ok

/-- Retain a potentially higher-order identity type by an ordinary Fω proof.
The test is sufficient, and uses the supplied type and source judgment only. -/
theorem ordinary_identity (ka : HasKind d a .star) (ok : supplierOK ka = true)
    (src : HasType d g Term.identity a) (wf : ∀ x ∈ g, HasKind d x .star) :
    Ordinary d g Term.identity a := by
  let n := ConversionKeys.key ka
  have kn := key_kind ka
  have normalized := HasType.conv src n.property.2 kn
  obtain ⟨v,hv⟩ := ordinary_normal n.val kn n.property.1 normalized ok wf
  exact ⟨.conv v n.property.2.sym ka,hv⟩

/-- Both tests inspect the same source declaration. If they pass, its
projection is inhabited by the identity and serves every first-order demand. -/
theorem common_identity (ctx : F1.FirstContext d) (wf : SubjectPreservation.WellFormed d g)
    (ka : HasKind d a .star) (uses : prefixOK ka = true) (value : supplierOK ka = true)
    (src : HasType d g Term.identity a) :
    F1.HasKind d (project ka) .star ∧ F1.HasType d g Term.identity (project ka) ∧
      ∀ {t}, F1.HasKind d t .star → HasType d [a] (.var 0) t →
        F1.HasType d [project ka] (.var 0) t :=
  common_projection ctx wf ka uses (ordinary_identity ka value src
    (fun x hx => F1.Embedding.hasKind_embed (wf x hx)))

/-- Replay a normalized unrestricted variable lookup at any term of its declaration. -/
theorem applyUse (h : LookupNormalForm.NormalUse d a t)
    (supplier : HasType d g m a) : HasType d g m t := by
  induction h generalizing g with
  | elim e =>
    induction e with
    | base => exact supplier
    | inst _ hk ih => exact .inst ih hk
    | conv _ cv hk ih => exact .conv ih cv hk
  | gen body cv hk ih => exact .conv (.gen (ih (PointwiseSource.under_binder supplier _))) cv hk

/-- A raw variable can use exactly the same type operations in any
environment giving its slot the same well-kinded declaration. -/
theorem slot_iff {i : Nat} (ka : HasKind d a .star) (slot : g[i]? = some a) :
    HasType d g (.var i) t ↔ HasType d [a] (.var 0) t :=
  ⟨fun h => applyUse (LookupNormalForm.of_hasType h rfl slot) (.var rfl ka),
   fun h => applyUse (LookupNormalForm.of_hasType h rfl rfl) (.var slot ka)⟩

/-- An old and new declaration that supply one another have the same clients.
If the new declaration belongs to F₁, the identity supplier and all first-order
client types can simultaneously be kept in F₁. -/
theorem via_first (ctx : F1.FirstContext d) (wf : ∀ x ∈ g, HasKind d x .star)
    (kp : F1.HasKind d p .star) (prod : HasType d g Term.identity a)
    (forward : HasType d [a] (.var 0) p) (back : HasType d [p] (.var 0) a) :
    F1.HasType d g Term.identity p ∧ ∀ {t}, F1.HasKind d t .star →
      HasType d [a] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  have val := applyUse (LookupNormalForm.of_hasType forward rfl rfl) prod
  refine ⟨(IdentityLookup.identity_iff ctx wf kp).mp val,?_⟩
  intro t kt request
  exact (variable_iff (g := [p]) (i := 0) ctx rfl kp kt).mp
    (applyUse (LookupNormalForm.of_hasType request rfl rfl) back)

/-- A higher-order declaration that observes its constructor at one input
can be replaced by ∀X.E(X). The template E may use X repeatedly, the input
may be open, and the claim covers every first-order demand at once. -/
theorem single_observation (ctx : F1.FirstContext d) (wf : ∀ x ∈ g, HasKind d x .star)
    (input : HasKind d u k) (template : F1.HasKind (.star :: d) e .star)
    (prod : HasType d g Term.identity (SingleObservation.high k u e)) :
    F1.HasType d g Term.identity (.all .star e) ∧ ∀ {t}, F1.HasKind d t .star →
      HasType d [SingleObservation.high k u e] (.var 0) t →
        F1.HasType d [.all .star e] (.var 0) t := by
  have body := F1.Embedding.hasKind_embed template
  have high := SingleObservation.high_kind input body
  have forward := (SingleObservation.typing_iff input body).mp (HasType.var (i := 0)
    (g := [SingleObservation.high k u e]) rfl high)
  have back := (SingleObservation.typing_iff input body).mpr (HasType.var (i := 0)
    (g := [.all .star e]) rfl (.all body))
  exact via_first ctx wf (.all template) prod forward back

/-- The independent scheme serves every first-order client of the finite
observed scheme, as soon as the independent scheme is well-kinded in F₁.
This direction requires neither distinctness nor monomorphic inputs. -/
theorem finite_clients {v : Fin n → Ty} (inputs : ∀ i, HasKind [] (v i) Finite.unaryKind)
    (kp : F1.HasKind [] (SchemeObservation.independent n e) .star)
    (ctx : F1.FirstContext d) (kt : F1.HasKind d t .star)
    (request : HasType d [SchemeObservation.source v e] (.var 0) t) :
    F1.HasType d [SchemeObservation.independent n e] (.var 0) t := by
  have localKind : F1.HasKind d (SchemeObservation.independent n e) .star := Shared.closed_kind kp
  have supplied := SchemeObservation.specialize_in inputs (F1.Embedding.hasKind_embed kp)
    (HasType.var (i := 0) (g := [SchemeObservation.independent n e]) rfl
      (F1.Embedding.hasKind_embed localKind))
  have moved := applyUse (LookupNormalForm.of_hasType request rfl rfl) supplied
  exact (variable_iff (g := [SchemeObservation.independent n e]) (i := 0)
    ctx rfl localKind kt).mp moved

/-- A closed normal supplier at finitely many distinct closed monomorphic
unary observations shares one F₁ declaration with all of its first-order
clients. The observation bound n and the number of clients are independent. -/
theorem finite_normal {v : Fin n → Ty} (inputs : ∀ i, HasKind [] (v i) Finite.unaryKind)
    (mono : ∀ i, MonomorphicObservation.ForallFree (v i))
    (distinct : ∀ i j, Conv (v i) (v j) → i = j)
    (shape : ObserverPairs.Ordinary e) (kind : HasKind (List.replicate n .star) e .star)
    (normal : SingleRedex.redexes m = 0) (producer : HasType [] [] m (SchemeObservation.source v e)) :
    F1.HasType [] [] m (SchemeObservation.independent n e) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [SchemeObservation.source v e] (.var 0) t →
          F1.HasType d [SchemeObservation.independent n e] (.var 0) t := by
  have supplier := (NormalProducer.lower_producer inputs mono distinct shape kind normal).mp producer
  exact ⟨supplier,fun ctx kt request =>
    finite_clients inputs (F1.Boundary.typing_is_proper supplier) ctx kt request⟩

/-- A single requested first-order type can itself be the common declaration
for the identity, regardless of the source declaration. -/
theorem one_identity (kt : F1.HasKind [] t .star) (producer : HasType [] [] Term.identity a)
    (request : HasType [] [a] (.var 0) t) :
    F1.HasType [] [] Term.identity t ∧ F1.HasType [] [t] (.var 0) t := by
  have source := applyUse (LookupNormalForm.of_hasType request rfl rfl) producer
  exact ⟨(IdentityLookup.identity_iff (d := []) (g := []) trivial (by simp) kt).mp source,.var rfl kt⟩

/-- With two demands, if one can supply the other, use it as the common
declaration. Comparability can be established in unrestricted Fω. -/
theorem comparable_pair (k₁ : F1.HasKind [] t₁ .star) (k₂ : F1.HasKind [] t₂ .star)
    (producer : HasType [] [] Term.identity a) (use₁ : HasType [] [a] (.var 0) t₁)
    (use₂ : HasType [] [a] (.var 0) t₂)
    (cmp : HasType [] [t₁] (.var 0) t₂ ∨ HasType [] [t₂] (.var 0) t₁) :
    ∃ p, F1.HasKind [] p .star ∧ F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) t₁ ∧ F1.HasType [] [p] (.var 0) t₂ := by
  rcases cmp with fwd | back
  · obtain ⟨val,self⟩ := one_identity k₁ producer use₁
    exact ⟨t₁,k₁,val,self,(variable_iff (d := []) (g := [t₁]) (i := 0) trivial rfl k₁ k₂).mp fwd⟩
  · obtain ⟨val,self⟩ := one_identity k₂ producer use₂
    exact ⟨t₂,k₂,val,(variable_iff (d := []) (g := [t₂]) (i := 0) trivial rfl k₂ k₁).mp back,self⟩

end FrontierResearch.Lowering.SharedLookup
