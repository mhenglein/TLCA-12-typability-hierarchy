import FrontierResearch.Lowering.LocalMatch

/-! Read every judgment and instantiation from a raw proof. Term application
uses the same projected domain in both premises. A type instantiation can
either recover a literal witness from this occurrence or use the projected
source argument up to constructor conversion. -/
namespace FrontierResearch.Lowering.LocalTrace

open Problem5 Problem5.Omega ConversionKeys LocalKinding LocalProjection OmegaTrace
open ProducersSyntax (omega_rename)

theorem unAll (h : HasKind d (.all q b) .star) : HasKind (q :: d) b .star := by
  cases h with | all hb => exact hb

theorem left (h : HasKind d (.arr a b) .star) : HasKind d a .star := by cases h; assumption
theorem right (h : HasKind d (.arr a b) .star) : HasKind d b .star := by cases h; assumption

private theorem instTarget (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) :
    F1.HasKind (d.map cut) (instantiate (project hb) (project ha)) .star :=
  F1.Boundary.kind_instantiate (project_kind hb) (project_kind ha)

def stepOK (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) : Bool :=
  (LocalMatch.pick (d.map cut) q (project hb) (project (kind_inst hb ha))).isSome ||
    (key (F1.Embedding.hasKind_embed (instTarget hb ha))).val ==
    (key (F1.Embedding.hasKind_embed (project_kind (kind_inst hb ha)))).val

theorem stepOK_iff (hb : HasKind (q :: d) b .star) (ha : HasKind d a q) :
    stepOK hb ha = true ↔
      (∃ w, F1.HasKind (d.map cut) w (cut q) ∧
        instantiate (project hb) w = project (kind_inst hb ha)) ∨
      Conv (instantiate (project hb) (project ha)) (project (kind_inst hb ha)) := by
  simp only [stepOK, Bool.or_eq_true, LocalMatch.pick_iff, beq_iff_eq, key_eq_iff]

theorem lower_step (hb : HasKind (q :: d) b .star) (ha : HasKind d a q)
    (ok : stepOK hb ha = true) (fn : F1.HasType (d.map cut) e m (.all (cut q) (project hb))) :
    F1.HasType (d.map cut) e m (project (kind_inst hb ha)) := by
  rcases (stepOK_iff hb ha).mp ok with ⟨w, hw, he⟩ | hc
  · rw [← he]
    exact .inst fn hw
  · exact .conv (.inst fn (project_kind ha))
      (ConversionReflection.reflect_conv (instTarget hb ha) (project_kind (kind_inst hb ha)) hc)
      (project_kind (kind_inst hb ha))

def accepts (t : Trace d g m a) : Bool :=
  match t with
  | .var _ _ => true
  | .lam _ b => accepts b
  | .app f u => accepts f && accepts u
  | .gen v => accepts v
  | .inst v ha => accepts v && stepOK (unAll (proper v.typing)) ha
  | .conv v _ _ => accepts v

/-- One fixed replacement for each term declaration throughout its scope. -/
inductive Env (d : List Kind) : List Ty → List Ty → Prop where
  | nil : Env d [] []
  | cons (ha : HasKind d a .star) : Env d g e → Env d (a :: g) (project ha :: e)

private theorem lookup {i : Nat} (env : Env d g e) (hk : HasKind d a .star) (h : g[i]? = some a) :
    e[i]? = some (project hk) := by
  induction env generalizing i with
  | nil => simp at h
  | cons ha _ ih =>
    cases i with
    | zero => cases Option.some.inj h; rfl
    | succ i => exact ih h

private theorem weaken (env : Env d g e) (q : Kind) :
    Env (q :: d) (g.map (Ty.rename Nat.succ)) (e.map (Ty.rename Nat.succ)) := by
  induction env with
  | nil => exact .nil
  | cons ha _ ih =>
    have h : HasKind (q :: d) _ _ := omega_rename (r := Nat.succ) ha (fun {_ _} hv => hv)
    simp only [List.map_cons]
    rw [← project_rename ha (e := q :: d) (r := Nat.succ) (fun {_ _} hv => hv)]
    exact .cons h ih

/-- Every accepting proof yields an F₁ proof of the identical raw subject. -/
theorem lower (t : Trace d g m a) (ok : accepts t = true) (env : Env d g e) :
    F1.HasType (d.map cut) e m (project (proper t.typing)) := by
  induction t generalizing e with
  | var h hk => exact .var (lookup env hk h) (project_kind hk)
  | lam ha t ih =>
    rw [project_arr ha (proper t.typing)]
    exact .lam (project_kind ha) (ih ok (.cons ha env))
  | app f u ihf ihu =>
    obtain ⟨okf, oku⟩ := Bool.and_eq_true_iff.mp ok
    have fn := ihf okf env
    rw [project_arr (left (proper f.typing)) (right (proper f.typing))] at fn
    exact .app fn (ihu oku env)
  | gen t ih =>
    rw [project_all (proper t.typing)]
    exact .gen (ih ok (weaken env _))
  | inst t ha ih =>
    obtain ⟨okt, oks⟩ := Bool.and_eq_true_iff.mp ok
    let hb := unAll (proper t.typing)
    have fn := ih okt env
    rw [project_all hb] at fn
    exact lower_step hb ha oks fn
  | conv t c hb ih =>
    rw [← project_conv (proper t.typing) hb c]
    exact ih ok env

private theorem context (wf : ∀ a ∈ g, HasKind d a .star) :
    ∃ e, Env d g e ∧ ∀ a ∈ e, F1.HasKind (d.map cut) a .star := by
  induction g with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons a g ih =>
    let ha := wf a (.head _)
    obtain ⟨e, he, ew⟩ := ih (fun x hx => wf x (.tail _ hx))
    refine ⟨project ha :: e, .cons ha he, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact project_kind ha
    · exact ew x hx

theorem typable (t : Trace d g m a) (ok : accepts t = true) (wf : ∀ x ∈ g, HasKind d x .star) :
    F1.Typable m := by
  obtain ⟨e, env, ew⟩ := context wf
  have first (xs : List Kind) : F1.FirstContext (xs.map cut) := by
    induction xs with
    | nil => trivial
    | cons j _ ih => exact ⟨cutFirst j, ih⟩
  exact ⟨d.map cut, e, _, first d, ew, lower t ok env⟩

end FrontierResearch.Lowering.LocalTrace
