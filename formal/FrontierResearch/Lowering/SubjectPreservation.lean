import FrontierResearch.Lowering.F1Abstraction
import FrontierResearch.Lowering.SubjectReductionSyntax

/-! Subject-level substitution and one-step preservation for the F₁ rules.

The type context is fixed by a derivation.  The only extra hypothesis needed
for term substitution is that every declaration in the source term context is
well-kinded.  This is exactly the hypothesis supplied by `F1.Typable`; it is
also what lets a de Bruijn variable which is introduced by a substitution be
typed at an arbitrary occurrence in the context.
-/
namespace FrontierResearch.Lowering.SubjectPreservation

open Problem5 Problem5.Omega
open Subject

abbrev WellFormed (d : List Kind) (g : List Ty) : Prop :=
  ∀ t ∈ g, F1.HasKind d t .star

abbrev TypedSub (d : List Kind) (g g' : List Ty) (s : Nat → Term) : Prop :=
  ∀ {i t}, g[i]? = some t → F1.HasType d g' (s i) t

private theorem cons_get_succ {α : Type} {x : α} {xs : List α}
    {i : Nat} {a : α} (h : xs[i]? = some a) :
    (x :: xs)[i + 1]? = some a := by
  simpa using h

private theorem map_rename_get {g : List Ty} {i : Nat} {a : Ty}
    (h : g[i]? = some a) :
    (g.map (Ty.rename Nat.succ))[i]? = some (a.rename Nat.succ) := by
  simpa using congrArg (Option.map (Ty.rename Nat.succ)) h

private theorem wellFormed_map_rename
    (wf : WellFormed d g) (q : Kind) :
    WellFormed (q :: d) (g.map (Ty.rename Nat.succ)) := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact F1.Boundary.kind_rename (wf a ha) (fun {_ _} h => by simp [h])

/-! Renaming a raw subject does not change its assigned type.  The premise
records how the old term context is looked up in the new one. -/
theorem typing_rename (h : F1.HasType d g m a) (r : Nat → Nat)
    {g' : List Ty}
    (env : ∀ {i t}, g[i]? = some t → g'[r i]? = some t) :
    F1.HasType d g' (Subject.rename r m) a := by
  induction h generalizing g' r with
  | var look hk => exact .var (env look) hk
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
      apply F1.HasType.lam hk
      apply ih (r := upRen r)
      intro i t look
      cases i with
      | zero => exact look
      | succ i =>
          have hi := env look
          simpa [upRen, Nat.succ_eq_add_one, Nat.add_assoc] using
            cons_get_succ (x := a0) hi
  | app hf hu ihf ihu => exact .app (ihf r env) (ihu r env)
  | gen hb ih =>
      apply F1.HasType.gen
      apply ih (r := r)
      intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
      have shifted := env hv
      exact map_rename_get shifted
  | inst hb hk ih => exact .inst (ih r env) hk
  | conv hb cv hk ih => exact .conv (ih r env) cv hk

theorem typing_weaken_head (h : F1.HasType d g m a) (q : Ty) :
    F1.HasType d (q :: g) (Subject.rename Nat.succ m) a := by
  apply typing_rename h Nat.succ
  intro i t look
  exact cons_get_succ look

/-! Capture-avoiding simultaneous term substitution.  At a type binder, the
substituted terms are retyped by `F1Abstraction.type_subst`, which shifts their
constructor types into the newly extended kind context. -/
theorem typing_subst (h : F1.HasType d g m a) (wf : WellFormed d g)
    {g' : List Ty} {s : Nat → Term}
    (hs : TypedSub d g g' s) :
    F1.HasType d g' (Subject.subst s m) a := by
  induction h generalizing g' s with
  | var look hk => exact hs look
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
      apply F1.HasType.lam hk
      apply ih
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | tail
        · exact hk
        · exact wf t tail
      · intro i t look
        cases i with
        | zero =>
            have eq : a0 = t := Option.some.inj (by simpa using look)
            exact eq ▸ F1.HasType.var (g := a0 :: g') rfl hk
        | succ i =>
            have hi := hs look
            have shifted := typing_rename hi Nat.succ
              (g' := a0 :: g')
              (fun {_ _} h => cons_get_succ (x := a0) h)
            simpa [Subject.lift, upRen] using shifted
  | app hf hu ihf ihu => exact .app (ihf wf hs) (ihu wf hs)
  | @gen k d0 m0 b0 g0 fk hb ih =>
      apply F1.HasType.gen
      apply ih
      · exact wellFormed_map_rename wf _
      · intro i t look
        rw [List.getElem?_map] at look
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
        have hsub := hs hv
        have shifted := F1Abstraction.type_subst hsub
          (e := k :: d0) (s := fun i => .var (Nat.succ i))
          (fun {_ _} h _ =>
            .var (cons_get_succ (x := k) h))
        have ctx_eq :
            g'.map (Ty.subst (fun i => .var (Nat.succ i))) =
              g'.map (Ty.rename Nat.succ) :=
          List.map_congr_left (fun x _ =>
            ConversionNormal.substVarRename x Nat.succ)
        rw [ctx_eq] at shifted
        rw [ConversionNormal.substVarRename v Nat.succ] at shifted
        exact shifted
  | inst hb hk ih => exact .inst (ih wf hs) hk
  | conv hb cv hk ih => exact .conv (ih wf hs) cv hk

theorem typing_inst (hbody : F1.HasType d (a :: g) body b)
    (harg : F1.HasType d g arg a) (wf : WellFormed d g) :
    F1.HasType d g (Subject.inst body arg) b := by
  have wa : F1.HasKind d a .star := F1.Boundary.typing_is_proper harg
  have wfbody : WellFormed d (a :: g) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact wa
    · exact wf t tail
  apply typing_subst hbody wfbody
  intro i t look
  cases i with
  | zero =>
      have eq : a = t := Option.some.inj (by simpa using look)
      exact eq ▸ harg
  | succ i =>
      have ht : g[i]? = some t := by simpa using look
      have htk := wf t (List.mem_of_getElem? ht)
      simpa [Subject.inst, Subject.one] using
        (F1.HasType.var (d := d) (g := g) ht htk)

/-! A single subject step preserves any fixed result type.  The `gen`, `inst`
and `conv` cases recurse through the typing derivation because those rules
leave the raw subject unchanged. -/
theorem typing_step (h : F1.HasType d g m a) (wf : WellFormed d g)
    (step : Subject.Step m n) : F1.HasType d g n a := by
  induction h generalizing n with
  | var look hk => cases step
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
      cases step with
      | lam inner =>
          have wfbody : WellFormed d0 (a0 :: g0) := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | tail
            · exact hk
            · exact wf t tail
          exact F1.HasType.lam hk (ih wfbody inner)
  | @app d0 g0 f0 a0 b0 u0 hf hu ihf ihu =>
      cases step with
      | beta body arg =>
          obtain ⟨a', b', hbody, cdom, ccod⟩ :=
            F1Abstraction.arrow_view hf
          have ka' := (F1.conv_wellKinded cdom).2
          have hu' := F1.HasType.conv hu cdom ka'
          have wf0 : WellFormed d0 g0 := by simpa using wf
          have wfbody : WellFormed d0 (a' :: g0) := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | tail
            · exact ka'
            · exact wf0 t tail
          exact .conv (typing_inst hbody hu' wf0) ccod
            (F1.Boundary.typing_is_proper (F1.HasType.app hf hu))
      | left inner => exact .app (ihf wf inner) hu
      | right inner => exact .app hf (ihu wf inner)
  | @gen k d0 m0 b0 g0 fk hb ih =>
      have wfbody : WellFormed (k :: d0) (g0.map (Ty.rename Nat.succ)) :=
        wellFormed_map_rename wf k
      exact F1.HasType.gen (ih wfbody step)
  | inst hb hk ih => exact .inst (ih wf step) hk
  | conv hb cv hk ih => exact .conv (ih wf step) cv hk

theorem typing_steps (h : F1.HasType d g m a) (wf : WellFormed d g)
    (steps : Subject.Steps m n) : F1.HasType d g n a := by
  induction steps generalizing a with
  | refl => exact h
  | cons step rest ih => exact ih (typing_step h wf step)

end FrontierResearch.Lowering.SubjectPreservation
