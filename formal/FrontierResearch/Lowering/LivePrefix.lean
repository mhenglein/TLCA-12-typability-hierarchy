import FrontierResearch.Lowering.LiveComponents
import FrontierResearch.Lowering.AtomicNormal

/-! The first two applications of b b c c have different force. A
closed normal consumer of a fresh atom accepts every F₁ argument.
Even with this guarantee, the next prefix tests full collapse. -/
namespace FrontierResearch.Lowering.LivePrefix
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open ObserverVariable (W K)
open LiveCollapse (D Collapse)
open LiveComponents (B spine)

def consumer (t : Ty) := Ty.all .star (.arr (.var 0) t)

private theorem closed_lam (m : Term) (sc : freeWidth m = 0)
    (nf : redexes m = 0) : ∃ b, m = .lam b := by
  induction m with
  | var i => simp [freeWidth] at sc
  | lam b => exact ⟨b,rfl⟩
  | app f a ih _ =>
    have sz : freeWidth f = 0 := by
      simp only [freeWidth] at sc
      omega
    simp only [redexes] at nf
    obtain ⟨b,rfl⟩ := ih sz (by omega)
    change 1 + redexes (.lam b) + redexes a = 0 at nf
    omega

private theorem lift_closed (h : F1.HasType [] [] m t) : F1.HasType d g m t := by
  have base : F1.HasType d [] m t := CriticalHead.empty_to_kinds (n := 0) h
  have moved : F1.HasType d g (rename id m) t :=
    SubjectPreservation.typing_rename base id (by simp)
  rwa [rename_id] at moved

/-- Lower a closed normal ∀X.X → T, retaining the variable input.
The result may depend on the fresh variable, and T is unrestricted. -/
theorem lower (h : HasType [] [] b (consumer t)) (nf : redexes b = 0) :
    ∃ r, F1.HasType [] [] b (consumer r) := by
  obtain ⟨m,rfl⟩ := closed_lam b (Nat.eq_zero_of_le_zero (source_scope h)) nf
  obtain ⟨a,q,src,cv,_⟩ := NormalInversion.arrow_lambda (NormalInversion.lambda_all h)
  have fixed : AtomicNormal.AtomicTail 0 [a] := by
    intro i y _ look
    have mem := List.mem_of_getElem? look
    cases List.mem_singleton.mp mem
    exact ⟨0,cv⟩
  have pass := AtomicNormal.source_check src nf fixed
  have k : F1.HasKind [.star] (.var 0) .star := .var rfl
  obtain ⟨r,typed⟩ := AtomicNormal.first_of_check (g := [.var 0]) (d := [.star])
    pass (by simpa using source_scope src) (by simpa using k)
  exact ⟨r,.gen (.lam k typed)⟩

/-- The single recovered scheme works in every context, at the exact
argument type supplied by the client. -/
theorem uniform (h : HasType [] [] b (consumer t)) (nf : redexes b = 0) :
    ∃ r, F1.HasType [] [] b (consumer r) ∧
      ∀ {d g m a}, F1.HasType d g m a → F1.HasType d g (.app b m) (instantiate r a) := by
  obtain ⟨r,hb⟩ := lower h nf
  refine ⟨r,hb,?_⟩
  intro d g m a arg
  have fn : F1.HasType d g b (consumer r) := lift_closed hb
  exact .app (.inst fn (F1.Boundary.typing_is_proper arg)) arg

theorem applies (h : HasType [] [] b (consumer t)) (nf : redexes b = 0)
    (arg : F1.Typable a) : F1.Typable (.app b a) := by
  obtain ⟨_,_,all⟩ := uniform h nf
  obtain ⟨d,g,p,ok,wf,ha⟩ := arg
  exact ⟨d,g,_,ok,wf,all ha⟩

theorem self (h : HasType [] [] b (consumer t)) (nf : redexes b = 0) :
    F1.Typable (.app b b) ∧ F1.Typable (.app Term.selfApp b) := by
  obtain ⟨r,hb,all⟩ := uniform h nf
  have k := F1.Boundary.typing_is_proper hb
  have x : F1.HasType [] [consumer r] (.var 0) (consumer r) := .var rfl k
  exact ⟨⟨[],[],_,trivial,by simp,all hb⟩,
    ⟨[],[],_,trivial,by simp,
      .app (.lam k (.app (.inst x k) x)) hb⟩⟩

/-- After b b, the next argument may already be essential. -/
def stage (b c : Term) := Term.app (.app b b) c
def earlyBody := Term.lam (.lam (.app (.var 1) K))
def early := Term.lam earlyBody
def late := LiveApply.selectArg K
def delay (m : Term) := Term.lam (rename Nat.succ m)

private theorem kd : F1.HasKind d D .star :=
  .arr (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))
    (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))

theorem early_type : F1.HasType d g early B :=
  .gen (.lam (.var rfl) (.lam kd (.lam kd
    (.app (.var (i := 1) rfl kd) (IdentityOperator.k_first _ _)))))

theorem late_type : F1.HasType d g late B :=
  .gen (.lam (.var rfl) (.lam kd (.lam kd
    (.app (.var rfl kd) (IdentityOperator.k_first _ _)))))

theorem stage_high (hb : HasType [] [] b B) (hc : HasType [] [] c D) :
    HasType [] [] (stage b c) (.arr D W) := by
  have arg := HasType.inst hb (F1.Embedding.hasKind_embed kd)
  exact .app (.app (.inst hb (LocalKinding.proper arg)) arg) hc

private theorem restore_early : PolymorphicExpansion.Restores (.app early early) earlyBody := by
  intro d g t _ ht
  have hb : F1.HasType d g early B := early_type
  exact .app (.lam (F1.Boundary.typing_is_proper hb)
    (SubjectPreservation.typing_weaken_head ht B)) hb

/-- Both directions preserve every target judgment. The result is a
lambda with an unused binder, also for c containing free variables. -/
theorem early_iff (wf : SubjectPreservation.WellFormed d g) :
    F1.HasType d g (stage early c) t ↔ F1.HasType d g (delay (.app c K)) t := by
  constructor
  · intro h
    have middle : F1.HasType d g (.app earlyBody c) t :=
      SubjectPreservation.typing_step h wf (.left (.beta _ _))
    exact SubjectPreservation.typing_step middle wf (.beta _ _)
  · intro h
    apply restore_early.left wf
    exact PolymorphicExpansion.linear_beta (by decide) h wf

private theorem delay_iff : F1.Typable (delay m) ↔ F1.Typable m := by
  constructor
  · intro h
    have body := FixedResultReduction.body_typable h
    let n := freeWidth (rename Nat.succ m)
    obtain ⟨p,hp⟩ := CriticalHead.common_context body (n := n+1) (Nat.le_succ _)
    change F1.HasType [] (List.replicate (n+1) FreeHeadLowering.bottom) (rename Nat.succ m) p at hp
    have low : F1.HasType [] (List.replicate n FreeHeadLowering.bottom) m p :=
      PolymorphicExpansion.drop_head (a := FreeHeadLowering.bottom)
        (by simpa [List.replicate_succ] using hp)
    refine ⟨[],_,_,trivial,?_,low⟩
    intro t ht
    exact (List.mem_replicate.mp ht).2 ▸ F1.HasKind.all (.var rfl)
  · rintro ⟨d,g,t,ok,wf,h⟩
    exact ⟨d,g,_,ok,wf,.lam kd (SubjectPreservation.typing_weaken_head h D)⟩

theorem early_low : F1.Typable (stage early c) ↔ F1.Typable (.app c K) := by
  rw [← delay_iff (m := .app c K)]
  constructor <;> rintro ⟨d,g,t,ok,wf,h⟩ <;> refine ⟨d,g,t,ok,wf,?_⟩
  · exact (early_iff wf).mp h
  · exact (early_iff wf).mpr h

/-- The other projection postpones the entire call to the last argument. -/
theorem late_low : F1.Typable (stage late c) ↔ F1.Typable c := by
  refine ⟨FixedResultReduction.argument_typable,?_⟩
  rintro ⟨d,g,t,ok,wf,h⟩
  have hb : F1.HasType d g late B := late_type
  have funPart : F1.HasType d g late (.arr B (.arr t (.arr D W))) :=
    .lam (F1.Boundary.typing_is_proper hb) (.lam (F1.Boundary.typing_is_proper h)
      (.lam kd (.app (.var rfl kd) (IdentityOperator.k_first _ _))))
  exact ⟨d,g,_,ok,wf,.app (.app funPart hb) h⟩

theorem late_full : F1.Typable (spine late c) ↔ F1.Typable (.app c K) :=
  LiveComponents.low_iff.symm.trans (LiveApply.low (f := c) (u := K)).2

theorem stage_iff : Collapse ↔ ∀ b c, redexes b = 0 → redexes c = 0 →
    HasType [] [] b B → HasType [] [] c D → F1.Typable (stage b c) := by
  constructor
  · intro all b c _ _ hb hc
    exact all _ ⟨[],[],.arr D W,by simp,stage_high hb hc⟩
  · intro test
    apply collapse_iff_applications.mpr
    intro p _ nf _ hp
    exact early_low.mp (test early p (by decide) nf (F1.Embedding.hasType_embed early_type) hp)

end FrontierResearch.Lowering.LivePrefix
