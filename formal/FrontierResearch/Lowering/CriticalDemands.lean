import FrontierResearch.Lowering.CriticalHead
import FrontierResearch.Lowering.QuantifiedClients

/-! Type requests made by copies of an operand in a fully polymorphic
typing of a head contractum. Each request is closed before copies are joined. -/
namespace FrontierResearch.Lowering.CriticalDemands

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator LinearExpansion
open SubjectPreservation OpenObservations

/-- All free term variables can share the declaration ∀X.X. -/
abbrev context (n : Nat) : List Ty := List.replicate n FreeHeadLowering.bottom

/-- One variable with declaration p can be used at the closed type a. -/
abbrev Serves (p a : Ty) : Prop := F1.HasType [] [p] (.var 0) a

private theorem closed_shift (h : F1.HasKind [] p .star) : p.rename Nat.succ = p := by
  rw [← ConversionNormal.substVarRename, Shared.closed_sub h]

private theorem in_kinds (h : F1.HasType [] g m t) : F1.HasType d g m t := by
  have x := F1Abstraction.type_subst (e := d) (s := Ty.var) h (by simp)
  have same : Ty.subst Ty.var = id := funext ConversionCore.tyIdentity
  simpa [same] using x

private theorem close_request (first : F1.FirstContext d) (h : F1.HasType d (context n) u t) :
    F1.HasType [] (context n) u (quantify d t) := by
  induction d generalizing t with
  | nil => exact h
  | cons q d ih =>
    haveI : F1.FirstKind q := first.1
    apply ih first.2 (t := .all q t)
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom] using h

private theorem reopen (first : F1.FirstContext d) (kt : F1.HasKind d t .star)
    (use : Serves p (quantify d t)) (look : g[i]? = some p) : F1.HasType d g (.var i) t := by
  have openUse := QuantifiedClients.specialize_prefix first kt Ty.var
    (fun _ _ h _ => F1.HasKind.var h) (in_kinds (d := d) use)
  rw [ConversionCore.tyIdentity] at openUse
  apply typing_rename openUse (fun _ => i)
  intro j b old
  cases j with
  | zero => cases old; exact look
  | succ j => simp at old

private def raise : Nat → Term → Term
  | 0, u => u
  | k+1, u => rename Nat.succ (raise k u)

private theorem remove_locals (pre : List Ty)
    (h : F1.HasType d (pre ++ g) (raise pre.length u) t) : F1.HasType d g u t := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (PolymorphicExpansion.drop_head h)

private theorem insert_after (pre : List Ty) (p : Ty) (g : List Ty) :
    insertAt pre.length p (pre ++ g) = pre ++ p :: g := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [insertAt,ih]

private abbrev plug (k : Nat) (b u : Term) := subst (eraseSub k (raise k u)) b

private def BodyReport (n : Nat) (u b : Term) (d : List Kind) (pre : List Ty) (t : Ty) : Prop :=
  ∃ xs : List Ty, xs.length = occurrences pre.length b ∧
    (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
    ∀ {p}, F1.HasKind [] p .star → (∀ a ∈ xs, Serves p a) →
      F1.HasType d (pre ++ p :: context n) b t

private theorem variable_report (first : F1.FirstContext d) (pre : List Ty)
    (h : F1.HasType d (pre ++ context n) (plug pre.length (.var i) u) t) :
    BodyReport n u (.var i) d pre t := by
  by_cases same : i = pre.length
  · subst i
    have arg : F1.HasType d (pre ++ context n) (raise pre.length u) t := by
      simpa [plug,subst,eraseSub] using h
    refine ⟨[quantify d t],by simp [occurrences],?_,?_⟩
    · intro a ha
      rcases List.mem_singleton.mp ha with rfl
      exact close_request first (remove_locals pre arg)
    · intro p _ calls
      exact reopen first (F1.Boundary.typing_is_proper arg) (calls _ (by simp)) (by simp)
  · have none : occurrences pre.length (.var i) = 0 := by simp [occurrences, Ne.symm same]
    refine ⟨[],none.symm,by simp,?_⟩
    intro p _ _
    simpa [insert_after] using PolymorphicExpansion.unused h none p

private theorem collect (h : F1.HasType d g m t) (first : F1.FirstContext d) :
    ∀ (pre : List Ty) (b : Term), g = pre ++ context n →
      m = plug pre.length b u → BodyReport n u b d pre t := by
  induction h with
  | @var g i a d look hk =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_report first pre (raw ▸ F1.HasType.var look hk)
    | lam | app => cases raw
  | @lam d a g m t hk h ih =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_report first pre (raw ▸ F1.HasType.lam hk h)
    | app => cases raw
    | lam b =>
      have e := Term.lam.inj raw
      rw [eraseSub_lift] at e
      obtain ⟨xs,len,each,replay⟩ := ih first (a :: pre) b rfl e
      exact ⟨xs,len,each,fun kp use => .lam hk (replay kp use)⟩
  | @app d g f dom cod v hf hv ihf ihv =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_report first pre (raw ▸ F1.HasType.app hf hv)
    | lam => cases raw
    | app l r =>
      obtain ⟨left,right⟩ := Term.app.inj raw
      obtain ⟨xs,lenx,ex,rx⟩ := ihf first pre l rfl left
      obtain ⟨ys,leny,ey,ry⟩ := ihv first pre r rfl right
      refine ⟨xs ++ ys,by simp [occurrences,lenx,leny],?_,?_⟩
      · intro a ha
        exact (List.mem_append.mp ha).elim (ex a) (ey a)
      · intro p kp use
        exact .app (rx kp (fun a ha => use a (List.mem_append_left _ ha)))
          (ry kp (fun a ha => use a (List.mem_append_right _ ha)))
  | @gen q d m t g fq h ih =>
    intro pre b eq raw
    subst g
    obtain ⟨xs,len,each,replay⟩ := ih ⟨fq,first⟩ (pre.map (Ty.rename Nat.succ)) b
      (by simp [context, FreeHeadLowering.bottom]) (by simpa using raw)
    refine ⟨xs,by simpa using len,each,?_⟩
    intro p kp use
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom,closed_shift kp] using replay kp use
  | inst _ hk ih =>
    intro pre b eq raw
    obtain ⟨xs,len,each,replay⟩ := ih first pre b eq raw
    exact ⟨xs,len,each,fun kp use => .inst (replay kp use) hk⟩
  | conv _ cv hk ih =>
    intro pre b eq raw
    obtain ⟨xs,len,each,replay⟩ := ih first pre b eq raw
    exact ⟨xs,len,each,fun kp use => .conv (replay kp use) cv hk⟩

private def HeadReport (n : Nat) (u b : Term) (d : List Kind) (vs : List Term) (t : Ty) : Prop :=
  ∃ xs : List Ty, xs.length = occurrences 0 b ∧
    (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
    ∀ {p}, F1.HasType [] (context n) u p → (∀ a ∈ xs, Serves p a) →
      F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t

private theorem root_report (h : F1.HasType d (context n) (inst b u) t) (first : F1.FirstContext d) :
    HeadReport n u b d [] t := by
  obtain ⟨xs,len,each,replay⟩ := collect (u := u) h first [] b rfl
    (by simp [plug,raise,eraseSub_zero,inst])
  refine ⟨xs,len,each,?_⟩
  intro p arg use
  have kp := F1.Boundary.typing_is_proper arg
  have hd := in_kinds (d := d) arg
  exact .app (.lam (F1.Boundary.typing_is_proper hd) (replay kp use)) hd

private theorem at_spine (h : F1.HasType d g m t) (first : F1.FirstContext d)
    (eqg : g = context n) :
    ∀ vs, m = Splice.apps (inst b u) vs → HeadReport n u b d vs t := by
  induction h with
  | @var g i a d look hk =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,v,rfl⟩
    · change Term.var i = inst b u at raw
      exact root_report (raw ▸ F1.HasType.var look hk) first
    · simp [List.concat_eq_append,Splice.apps,List.foldl_append] at raw
  | @lam d a g b' t hk body ih =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,v,rfl⟩
    · change Term.lam b' = inst b u at raw
      exact root_report (raw ▸ F1.HasType.lam hk body) first
    · simp [List.concat_eq_append,Splice.apps,List.foldl_append] at raw
  | @app d g f a c v hf hv ih _ =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,w,rfl⟩
    · change Term.app f v = inst b u at raw
      exact root_report (raw ▸ F1.HasType.app hf hv) first
    · have split : f = Splice.apps (inst b u) ys ∧ v = w := by
        simpa [List.concat_eq_append,Splice.apps,List.foldl_append] using raw
      obtain ⟨old,rfl⟩ := split
      obtain ⟨xs,len,each,replay⟩ := ih first rfl ys old
      refine ⟨xs,len,each,?_⟩
      intro p arg use
      simpa [List.concat_eq_append,Splice.apps,List.foldl_append] using F1.HasType.app (replay arg use) hv
  | @gen q d m t g fq h ih =>
    subst g
    intro vs raw
    obtain ⟨xs,len,each,replay⟩ := ih ⟨fq,first⟩ (by simp [context,FreeHeadLowering.bottom]) vs raw
    refine ⟨xs,len,each,?_⟩
    intro p arg use
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using replay arg use
  | inst _ hk ih =>
    intro vs raw
    obtain ⟨xs,len,each,replay⟩ := ih first eqg vs raw
    exact ⟨xs,len,each,fun arg use => .inst (replay arg use) hk⟩
  | conv _ cv hk ih =>
    intro vs raw
    obtain ⟨xs,len,each,replay⟩ := ih first eqg vs raw
    exact ⟨xs,len,each,fun arg use => .conv (replay arg use) cv hk⟩

/-- Read one closed request per use from a typing of the head reduct.
A common declaration for those requests restores the entire program at its
original result, including its trailing applications. -/
theorem head_requests (first : F1.FirstContext d)
    (h : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    ∃ xs : List Ty, xs.length = occurrences 0 b ∧
      (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
      ∀ {p}, F1.HasType [] (context n) u p → (∀ a ∈ xs, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t :=
  at_spine h first rfl vs rfl

/-- An operand of type p must supply every requested type through the same declaration. -/
def Common (n : Nat) (u : Term) (xs : List Ty) : Prop :=
  ∃ p, F1.HasType [] (context n) u p ∧ ∀ a ∈ xs, Serves p a

/-- Every critical head has a finite family of genuine operand typings that
no single declaration of that operand serves. The list records multiplicity. -/
theorem critical_family (critical : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs))
    (scope : freeWidth (Splice.apps (inst b u) vs) ≤ n) :
    ∃ xs : List Ty, xs.length = occurrences 0 b ∧
      (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧ ¬ Common n u xs := by
  obtain ⟨t,low⟩ := CriticalHead.common_context
    (critical.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))) scope
  obtain ⟨xs,len,each,replay⟩ := head_requests (d := []) trivial low
  refine ⟨xs,len,each,?_⟩
  rintro ⟨p,arg,use⟩
  apply critical.fails
  refine ⟨[],context n,t,trivial,?_,replay arg use⟩
  intro z hz
  have eq := (List.mem_replicate.mp hz).2
  exact eq ▸ F1.HasKind.all (F1.HasKind.var rfl)

end FrontierResearch.Lowering.CriticalDemands
