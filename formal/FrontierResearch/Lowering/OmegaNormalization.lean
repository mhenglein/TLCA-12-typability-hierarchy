import FrontierResearch.Lowering.TermCandidates
import FrontierResearch.Lowering.OmegaConstructorSound
import FrontierResearch.Lowering.LeibnizOperand

/-! A fundamental theorem for all six Curry-style Fω typing rules. Every
typed raw term, including an open term, is strongly normalizing. The finite
path reaches full beta-normal form. The constructor model supplies conversion. -/
namespace FrontierResearch.Lowering.OmegaNormalization
open Problem5 Problem5.Omega Subject TermCandidates OmegaConstructorModel OmegaConstructorSound

private def defaultValue : (q : Kind) → Sem Candidate q
  | .star => base
  | .arr _ j => fun _ => defaultValue j

private def model : Model Candidate where
  arrow := TermCandidates.arrow
  all q := intersect (defaultValue q)
  default := defaultValue

private def Values (ρ : KEnv Candidate d) (g : List Ty) (s : Nat → Term) : Prop :=
  ∀ {i a}, g[i]? = some a → ∀ k : HasKind d a .star, (interp_of_kind model ρ k).holds (s i)

private theorem shift_values {ρ : KEnv Candidate d} (vals : Values ρ g s) (wf : ∀ t ∈ g, HasKind d t .star)
    (x : Sem Candidate q) : Values (KEnv.cons x ρ) (g.map (Ty.rename Nat.succ)) s := by
  intro i a look ka
  rw [List.getElem?_map] at look
  obtain ⟨original,atIndex,same⟩ := Option.map_eq_some_iff.mp look
  subst a
  have old := wf original (List.mem_of_getElem? atIndex)
  rw [interp_shift (M := model) old ρ x]
  exact vals atIndex old

private theorem realizes (h : HasType d g m a) (wf : ∀ t ∈ g, HasKind d t .star)
    (ρ : KEnv Candidate d) (s : Nat → Term) (vals : Values ρ g s) :
    (interp_of_kind model ρ (LocalKinding.proper h)).holds (subst s m) := by
  induction h generalizing s with
  | var look k => exact vals look k
  | @lam d a g b c ka typed ih =>
    have kc := LocalKinding.proper typed
    rw [interp_arr (M := model) ρ ka kc]
    apply abstraction
    intro r u hu
    refine ih ?_ ρ (extend s r u) ?_
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | hm
      · exact ka
      · exact wf t hm
    · intro i t look kt
      cases i with
      | zero => cases look; exact hu
      | succ i => exact (interp_of_kind model ρ kt).renamed (vals look kt) r
  | app hf hx ihf ihx =>
    have ka := LocalKinding.proper hx
    have kb := LocalKinding.proper (HasType.app hf hx)
    have realF := ihf wf ρ s vals
    rw [interp_arr (M := model) ρ ka kb] at realF
    exact application realF (ihx wf ρ s vals)
  | @gen q d g m b body ih =>
    have kb := LocalKinding.proper body
    rw [interp_all (M := model) ρ kb]
    intro x
    apply ih _ (.cons x ρ) s (shift_values vals wf x)
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact ProducersSyntax.omega_rename (wf v hv) (fun h => h)
  | @inst d g m q b a f ka ih =>
    have kb : HasKind (q :: d) b .star := by cases LocalKinding.proper f; assumption
    rw [interp_instantiate (M := model) kb ka ρ]
    have hAll := ih wf ρ s vals
    rw [interp_all (M := model) ρ kb] at hAll
    exact hAll (interp_of_kind model ρ ka)
  | conv h cv kb ih =>
    rw [← interp_conv (M := model) (LocalKinding.proper h) kb cv ρ]
    exact ih wf ρ s vals

/-- Every open or closed derivation in a well-formed term context gives a
strong normalization proof for every reduction order on the same raw subject. -/
theorem strong (h : HasType d g m a) (wf : ∀ t ∈ g, HasKind d t .star) :
    Strong m := by
  let ρ := defaultEnv model d
  have val : Values ρ g Term.var := fun {_ _} _ k => (interp_of_kind model ρ k).variable _
  have normal := (interp_of_kind model ρ (LocalKinding.proper h)).strong (realizes h wf ρ Term.var val)
  have eq : subst Term.var m = m := (VariableSpine.subst_vars m id).trans (rename_id m)
  exact eq ▸ normal

/-- Simultaneously substitute members of the least candidate for the free
variables of any Fω-typable term. Adequacy applies even when the replacement
terms come without typing derivations at the declared variable types. -/
theorem strong_subst_least (h : Omega.Typable m) (s : Nat → Term)
    (entries : ∀ i, least.holds (s i)) : Strong (subst s m) := by
  obtain ⟨d, g, a, wf, typed⟩ := h
  let ρ := defaultEnv model d
  have vals : Values ρ g s := fun {i _} _ k =>
    (least_iff_all.mp (entries i)) (interp_of_kind model ρ k)
  exact (interp_of_kind model ρ (LocalKinding.proper typed)).strong (realizes typed wf ρ s vals)

theorem normalizes (h : HasType d g m a) (wf : ∀ t ∈ g, HasKind d t .star) :
    Normalizes m := (strong h wf).normalizes

theorem of_typable (h : Omega.Typable m) : Normalizes m := by
  obtain ⟨_,_,_,wf,typed⟩ := h
  exact normalizes typed wf

/-- At the identity type the endpoint of full term normalization is fixed. -/
theorem identity_reduct (src : HasType [] [] m Rigid.unitTy) : Steps m Term.identity := by
  obtain ⟨n,path,normal⟩ := normalizes src (by simp)
  have equal := NormalProducer.normal_at_identity (SpliceOmega.typing_steps src (by simp) path) normal
  exact equal ▸ path

/-- Every closed inhabitant reduces to identity and forces equality of the
two constructors, even with free type variables in their kind context. -/
theorem leibniz (src : HasType d [] m (ConstantConstructorJoin.arg c e))
    (kc : HasKind d c .star) (ke : HasKind d e .star) :
    Steps m Term.identity ∧ Conv c e := by
  obtain ⟨n,path,normal⟩ := normalizes src (by simp)
  obtain ⟨rfl,equal⟩ := LeibnizOperand.of_normal_reduct src kc ke path normal
  exact ⟨path,equal⟩

theorem leibniz_inhabited_iff (kc : HasKind d c .star) (ke : HasKind d e .star) :
    (∃ m, HasType d [] m (ConstantConstructorJoin.arg c e)) ↔ Conv c e := by
  constructor
  · rintro ⟨m,src⟩
    exact (leibniz src kc ke).2
  · exact fun equal => ⟨Term.identity,(LeibnizOperand.identity_iff kc ke).mpr equal⟩

private theorem along (expand : ∀ {m n}, Omega.Typable m → Step m n → F1.Typable n → F1.Typable m)
    (path : Steps m n) (src : Omega.Typable m) (low : F1.Typable n) : F1.Typable m := by
  induction path with
  | refl => exact low
  | cons step _ ih =>
    apply expand src step
    obtain ⟨d,g,t,wf,typed⟩ := src
    exact ih ⟨d,g,t,wf,SpliceOmega.typing_steps typed wf (.cons step (.refl _))⟩ low

/-- Typing the normal form is always possible. Retyping a single step
backwards on a source-typable subject is equivalent to the open implication. -/
theorem collapse_iff_expansion :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ∀ {m n}, Omega.Typable m → Step m n → F1.Typable n → F1.Typable m := by
  constructor
  · exact fun all _ _ src _ _ => all _ src
  · intro expand m source
    obtain ⟨n,path,normal⟩ := of_typable source
    exact along expand path source (SingleRedex.normal_typable normal)

end FrontierResearch.Lowering.OmegaNormalization
