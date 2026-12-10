import FrontierResearch.Lowering.ExactLookup

/-! An executable sufficient condition on an entire Fω proof. A low prefix at
a variable declaration or at a computed result licenses a chain of eliminations.
The original term context, including each local binder, is kept during replay. -/
namespace FrontierResearch.Lowering.PrefixLowering

open Problem5 Problem5.Omega OmegaTrace LocalReduction ExactLookup
open LookupNormalForm LocalKinding LocalSubstitution

/-- A source variable can restart from its own declaration, even after
intervening introductions in the proof of that same lookup. -/
private def lookupOK (d : List Kind) (g : List Ty) : Term → Bool
  | .var i =>
    match g[i]? with
    | some a => if h : ProducersReadback.infer d a = some .star then
        prefixOK (ProducersReadback.infer_iff.mp h) else false
    | none => false
  | _ => false

private theorem lookup_replay (ht : HasType d g m t) (yes : lookupOK d g m = true) :
    Ordinary d g m t := by
  cases m with
  | var i =>
    cases here : g[i]? with
    | none => simp [lookupOK,here] at yes
    | some a =>
      by_cases hk : ProducersReadback.infer d a = some .star
      · exact variable_prefix_replay ht here (ProducersReadback.infer_iff.mp hk)
          (by simpa [lookupOK,here,hk] using yes)
      · simp [lookupOK,here,hk] at yes
  | lam b => cases yes
  | app f a => cases yes

/-- A low-prefix result anywhere in the final instantiation/conversion chain. -/
def supported (tr : Trace d g m t) : Bool :=
  match tr with
  | .inst v _ | .conv v _ _ => supported v || prefixOK (proper tr.typing)
  | _ => prefixOK (proper tr.typing)

/-- A leading generalization can be opened by proof substitution, including
when conversions separate it from its elimination. -/
private def introduced : Trace d g m t → Bool
  | .gen _ => true
  | .conv v _ _ => introduced v
  | _ => false

/-- At a high instantiation use a supported chain, open an introduction, or
replay a variable from its own low-prefix declaration. All tests read the source. -/
def admissible : Trace d g m t → Bool
  | .var _ _ => true
  | .lam _ v | .gen v | .conv v _ _ => admissible v
  | .app f u => admissible f && admissible u
  | @Trace.inst d g m q _ _ v _ =>
    (admissible v && (F1.firstKind q || supported v || introduced v)) || lookupOK d g m

private theorem appendElim (left : Elim d a b) (right : Elim d b t) : Elim d a t := by
  induction right with
  | base => exact left
  | inst _ hk ih => exact .inst ih hk
  | conv _ cv hk ih => exact .conv ih cv hk

private abbrev Continue (d : List Kind) (g : List Ty) (m : Term) (t : Ty) :=
  ∀ {r}, Elim d t r → Ordinary d g m r

private theorem from_low (v : Ordinary d g m t) (hk : HasKind d t .star)
    (ok : prefixOK hk = true) : Continue d g m t :=
  fun e => replay_prefix (.elim e) v hk ok

private abbrev OpenAt (d : List Kind) (g : List Ty) (m : Term) (t : Ty) :=
  ∀ {k b a}, Conv t (.all k b) → HasKind (k :: d) b .star → HasKind d a k →
    Ordinary d g m (instantiate b a)

/-- The last two fields are conditional. Thus an inadmissible inner trace can
be discarded in full when the subject itself is a supported variable. -/
private structure Result (tr : Trace d g m t) : Prop where
  ordinary : Ordinary d g m t
  extend : supported tr = true → Continue d g m t
  openAt : introduced tr = true → OpenAt d g m t

private theorem open_gen (v : Ordinary (k :: d) (g.map (Ty.rename Nat.succ)) m t) :
    OpenAt d g m (.all k t) := by
  intro q b a cv kb ka
  obtain ⟨rfl, eq⟩ := NormalInversion.all_parts cv
  obtain ⟨src,good⟩ := v
  have opened := LocalReduction.substitute src good (single_valid ka)
  rw [NormalInversion.reopen] at opened
  obtain ⟨out,ok⟩ := opened
  exact ⟨.conv out (Rigid.raw_sub eq (FiniteClients.oneSub a)) (kind_inst kb ka),ok⟩

private theorem extend_step (src : Continue d g m a) (e : Elim d a b) : Continue d g m b :=
  fun tail => src (appendElim e tail)

private theorem lookup_extend (ht : HasType d g m t) (yes : lookupOK d g m = true) :
    Continue d g m t := by
  intro r chain
  have use : HasType d g m r := by
    induction chain with
    | base => exact ht
    | inst _ hk ih => exact .inst ih hk
    | conv _ cv hk ih => exact .conv ih cv hk
  exact lookup_replay use yes

private theorem sound (tr : Trace d g m t) (ok : admissible tr = true) : Result tr := by
  induction tr with
  | var here hk =>
    have v : Ordinary _ _ _ _ := ⟨.var here hk,rfl⟩
    exact ⟨v,from_low v hk,by simp [introduced]⟩
  | lam hk body ih =>
    obtain ⟨v,good⟩ := (ih ok).ordinary
    have out : Ordinary _ _ _ _ := ⟨.lam hk v,good⟩
    exact ⟨out,from_low out _,by simp [introduced]⟩
  | app f u ihf ihu =>
    have ⟨ofn,ou⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,ha⟩ := (ihf ofn).ordinary
    obtain ⟨b,hb⟩ := (ihu ou).ordinary
    have out : Ordinary _ _ _ _ := ⟨.app a b,Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩
    exact ⟨out,from_low out _,by simp [introduced]⟩
  | gen body ih =>
    have prior := (ih ok).ordinary
    obtain ⟨v,good⟩ := prior
    have out : Ordinary _ _ _ _ := ⟨.gen v,good⟩
    exact ⟨out,from_low out _,fun _ => open_gen ⟨v,good⟩⟩
  | conv body cv hk ih =>
    have prev := ih ok
    obtain ⟨v,good⟩ := prev.ordinary
    have out : Ordinary _ _ _ _ := ⟨.conv v cv hk,good⟩
    refine ⟨out,?_,fun has _ _ _ eq kb ka => prev.openAt has (cv.trans eq) kb ka⟩
    intro sup
    rcases Bool.or_eq_true_iff.mp sup with old | fresh
    · exact extend_step (prev.extend old) (.conv .base cv hk)
    · exact from_low out hk fresh
  | @inst d g m q b a body ka ih =>
    rcases Bool.or_eq_true_iff.mp ok with checked | varOK
    · obtain ⟨ob,site⟩ := Bool.and_eq_true_iff.mp checked
      have prev := ih ob
      let step : Elim d (.all q b) (instantiate b a) := .inst .base ka
      have out : Ordinary d g m (instantiate b a) := by
        rcases Bool.or_eq_true_iff.mp site with lowOrSupported | introOK
        · rcases Bool.or_eq_true_iff.mp lowOrSupported with low | sup
          · obtain ⟨v,good⟩ := prev.ordinary
            exact ⟨.inst v ka,Bool.and_eq_true_iff.mpr ⟨good,low⟩⟩
          · exact prev.extend sup step
        · exact prev.openAt introOK .refl (LocalTrace.unAll (proper body.typing)) ka
      refine ⟨out,?_,by simp [introduced]⟩
      intro sup
      rcases Bool.or_eq_true_iff.mp sup with old | fresh
      · exact extend_step (prev.extend old) step
      · exact from_low out _ fresh
    · have ht := (Trace.inst body ka).typing
      exact ⟨lookup_replay ht varOK,fun _ => lookup_extend ht varOK,by simp [introduced]⟩

/-- The same term, context and Fω result admit a proof with no high term instantiations. -/
theorem replay (tr : Trace d g m t) (ok : admissible tr = true) : Ordinary d g m t :=
  (sound tr ok).ordinary

/-- Every admitted well-formed source gives an F₁ typing of the same raw term. -/
theorem typable (tr : Trace d g m t) (ok : admissible tr = true)
    (wf : ∀ x ∈ g, HasKind d x .star) : F1.Typable m := by
  obtain ⟨out,good⟩ := replay tr ok
  exact (typable_iff_ordinary_proof m).mpr ⟨d,g,t,wf,out,good⟩

/-- When the external judgment belongs to F₁, the term, context and result
all stay identical in F₁. -/
theorem exact_typing (tr : Trace d g m t) (ok : admissible tr = true)
    (ctx : F1.FirstContext d) (wf : SubjectPreservation.WellFormed d g)
    (kt : F1.HasKind d t .star) : F1.HasType d g m t :=
  (replay tr ok).exact_typing ctx wf kt

end FrontierResearch.Lowering.PrefixLowering
