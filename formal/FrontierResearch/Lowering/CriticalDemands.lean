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

/-- Close the kind context of a request while keeping its uniform term declarations. -/
theorem close_request (first : F1.FirstContext d) (h : F1.HasType d (context n) u t) :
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

/-- Lift a copy of the operand past k term binders. -/
def liftOperand : Nat → Term → Term
  | 0, u => u
  | k+1, u => rename Nat.succ (liftOperand k u)

private theorem remove_locals (pre : List Ty)
    (h : F1.HasType d (pre ++ g) (liftOperand pre.length u) t) : F1.HasType d g u t := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (PolymorphicExpansion.drop_head h)

private theorem insert_after (pre : List Ty) (p : Ty) (g : List Ty) :
    insertAt pre.length p (pre ++ g) = pre ++ p :: g := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp [insertAt,ih]

private abbrev plug (k : Nat) (b u : Term) := subst (eraseSub k (liftOperand k u)) b

/-- A typing of the body after substitution, with the request at each marked
copy retained. The list is in left-to-right syntactic order. The head binder
is just beyond the local term assumptions in pre. -/
inductive BodyReads (n : Nat) (u : Term) :
    List Kind → List Ty → Term → Ty → List Ty → Prop where
  | copy : F1.HasType d (pre ++ context n) (liftOperand pre.length u) t →
      BodyReads n u d pre (.var pre.length) t [quantify d t]
  | other : i ≠ pre.length → F1.HasType d (pre ++ context n) (.var (eraseRen pre.length i)) t →
      BodyReads n u d pre (.var i) t []
  | lam : F1.HasKind d a .star → BodyReads n u d (a :: pre) b t xs →
      BodyReads n u d pre (.lam b) (.arr a t) xs
  | app : BodyReads n u d pre f (.arr a t) xs → BodyReads n u d pre v a ys →
      BodyReads n u d pre (.app f v) t (xs ++ ys)
  | gen : [F1.FirstKind q] → BodyReads n u (q :: d) (pre.map (Ty.rename Nat.succ)) b t xs →
      BodyReads n u d pre b (.all q t) xs
  | inst : BodyReads n u d pre b (.all q t) xs → F1.HasKind d a q →
      BodyReads n u d pre b (instantiate t a) xs
  | conv : BodyReads n u d pre b s xs → F1.Conv d .star s t → F1.HasKind d t .star →
      BodyReads n u d pre b t xs

private theorem variable_reads (pre : List Ty)
    (h : F1.HasType d (pre ++ context n) (plug pre.length (.var i) u) t) :
    ∃ xs, BodyReads n u d pre (.var i) t xs := by
  by_cases same : i = pre.length
  · subst i
    exact ⟨_,.copy (by simpa [plug,subst,eraseSub] using h)⟩
  · exact ⟨_,.other same (by simpa [plug,subst,eraseSub,same] using h)⟩

private theorem collect (h : F1.HasType d g m t) :
    ∀ (pre : List Ty) (b : Term), g = pre ++ context n →
      m = plug pre.length b u → ∃ xs, BodyReads n u d pre b t xs := by
  induction h with
  | @var g i a d look hk =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_reads pre (raw ▸ F1.HasType.var look hk)
    | lam | app => cases raw
  | @lam d a g m t hk h ih =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_reads pre (raw ▸ F1.HasType.lam hk h)
    | app => cases raw
    | lam b =>
      have e := Term.lam.inj raw
      rw [eraseSub_lift] at e
      obtain ⟨xs,read⟩ := ih (a :: pre) b rfl e
      exact ⟨xs,.lam hk read⟩
  | @app d g f dom cod v hf hv ihf ihv =>
    intro pre b eq raw
    subst g
    cases b with
    | var => exact variable_reads pre (raw ▸ F1.HasType.app hf hv)
    | lam => cases raw
    | app l r =>
      obtain ⟨left,right⟩ := Term.app.inj raw
      obtain ⟨xs,hx⟩ := ihf pre l rfl left
      obtain ⟨ys,hy⟩ := ihv pre r rfl right
      exact ⟨xs ++ ys,.app hx hy⟩
  | @gen q d m t g fq h ih =>
    intro pre b eq raw
    subst g
    obtain ⟨xs,read⟩ := ih (pre.map (Ty.rename Nat.succ)) b
      (by simp [context, FreeHeadLowering.bottom]) (by simpa using raw)
    exact ⟨xs,.gen read⟩
  | inst _ hk ih =>
    intro pre b eq raw
    obtain ⟨xs,read⟩ := ih pre b eq raw
    exact ⟨xs,.inst read hk⟩
  | conv _ cv hk ih =>
    intro pre b eq raw
    obtain ⟨xs,read⟩ := ih pre b eq raw
    exact ⟨xs,.conv read cv hk⟩

/-- Every recorded body request can be replayed under one fresh declaration. -/
theorem BodyReads.result (read : BodyReads n u d pre b t xs) (first : F1.FirstContext d) :
    xs.length = occurrences pre.length b ∧
    (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
    ∀ {p}, F1.HasKind [] p .star → (∀ a ∈ xs, Serves p a) → F1.HasType d (pre ++ p :: context n) b t := by
  induction read with
  | @copy d pre t arg =>
    refine ⟨by simp [occurrences],?_,?_⟩
    · intro a ha
      rcases List.mem_singleton.mp ha with rfl
      exact close_request first (remove_locals pre arg)
    · intro p _ calls
      exact reopen first (F1.Boundary.typing_is_proper arg) (calls _ (by simp)) (by simp)
  | @other i d pre t ne h =>
    have none : occurrences pre.length (.var i) = 0 := by simp [occurrences, Ne.symm ne]
    refine ⟨none.symm,by simp,?_⟩
    intro p _ _
    have embedded : F1.HasType d (pre ++ context n) (plug pre.length (.var i) u) t := by
      simpa [plug,subst,eraseSub,ne] using h
    simpa [insert_after] using PolymorphicExpansion.unused embedded none p
  | lam hk _ ih =>
    obtain ⟨len,each,replay⟩ := ih first
    exact ⟨len,each,fun kp use => .lam hk (replay kp use)⟩
  | app _ _ ihf ihv =>
    obtain ⟨lx,ex,rx⟩ := ihf first
    obtain ⟨ly,ey,ry⟩ := ihv first
    refine ⟨by simp [occurrences,lx,ly],?_,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (ex a) (ey a)
    · intro p kp use
      exact .app (rx kp (fun a ha => use a (List.mem_append_left _ ha)))
        (ry kp (fun a ha => use a (List.mem_append_right _ ha)))
  | gen _ ih =>
    obtain ⟨len,each,replay⟩ := ih ⟨inferInstance,first⟩
    refine ⟨by simpa using len,each,?_⟩
    intro p kp use
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom,closed_shift kp] using replay kp use
  | inst _ hk ih =>
    obtain ⟨len,each,replay⟩ := ih first
    exact ⟨len,each,fun kp use => .inst (replay kp use) hk⟩
  | conv _ cv hk ih =>
    obtain ⟨len,each,replay⟩ := ih first
    exact ⟨len,each,fun kp use => .conv (replay kp use) cv hk⟩

/-- A typing of the head contractum that retains its marked operand requests.
The trailing arguments keep their own typings. Implicit type rules can appear
at any point in the spine. -/
inductive Reads (n : Nat) (b u : Term) : List Kind → List Term → Ty → List Ty → Prop where
  | root : BodyReads n u d [] b t xs → Reads n b u d [] t xs
  | app : Reads n b u d vs (.arr a t) xs → F1.HasType d (context n) v a →
      Reads n b u d (vs ++ [v]) t xs
  | gen : [F1.FirstKind q] → Reads n b u (q :: d) vs t xs → Reads n b u d vs (.all q t) xs
  | inst : Reads n b u d vs (.all q t) xs → F1.HasKind d a q → Reads n b u d vs (instantiate t a) xs
  | conv : Reads n b u d vs s xs → F1.Conv d .star s t → F1.HasKind d t .star → Reads n b u d vs t xs

private theorem root_reads (h : F1.HasType d (context n) (inst b u) t) :
    ∃ xs, Reads n b u d [] t xs := by
  obtain ⟨xs,read⟩ := collect (u := u) h [] b rfl (by simp [plug,liftOperand,eraseSub_zero,inst])
  exact ⟨xs,.root read⟩

private theorem at_spine (h : F1.HasType d g m t) (eqg : g = context n) :
    ∀ vs, m = Splice.apps (inst b u) vs → ∃ xs, Reads n b u d vs t xs := by
  induction h with
  | @var g i a d look hk =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,v,rfl⟩
    · change Term.var i = inst b u at raw
      exact root_reads (raw ▸ F1.HasType.var look hk)
    · simp [List.concat_eq_append,Splice.apps,List.foldl_append] at raw
  | @lam d a g b' t hk body ih =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,v,rfl⟩
    · change Term.lam b' = inst b u at raw
      exact root_reads (raw ▸ F1.HasType.lam hk body)
    · simp [List.concat_eq_append,Splice.apps,List.foldl_append] at raw
  | @app d g f a c v hf hv ih _ =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,w,rfl⟩
    · change Term.app f v = inst b u at raw
      exact root_reads (raw ▸ F1.HasType.app hf hv)
    · have split : f = Splice.apps (inst b u) ys ∧ v = w := by
        simpa [List.concat_eq_append,Splice.apps,List.foldl_append] using raw
      obtain ⟨old,rfl⟩ := split
      obtain ⟨xs,read⟩ := ih rfl ys old
      exact ⟨xs,by simpa [List.concat_eq_append] using Reads.app read hv⟩
  | @gen q d m t g fq h ih =>
    subst g
    intro vs raw
    obtain ⟨xs,read⟩ := ih (by simp [context,FreeHeadLowering.bottom]) vs raw
    exact ⟨xs,.gen read⟩
  | inst _ hk ih =>
    intro vs raw
    obtain ⟨xs,read⟩ := ih eqg vs raw
    exact ⟨xs,.inst read hk⟩
  | conv _ cv hk ih =>
    intro vs raw
    obtain ⟨xs,read⟩ := ih eqg vs raw
    exact ⟨xs,.conv read cv hk⟩

private theorem BodyReads.reduct (r : BodyReads n u d pre b t xs) :
    F1.HasType d (pre ++ context n) (plug pre.length b u) t := by
  induction r with
  | copy arg => simpa [plug,subst,eraseSub] using arg
  | other ne h => simpa [plug,subst,eraseSub,ne] using h
  | lam hk _ ih =>
    apply F1.HasType.lam hk
    simpa [plug,subst,eraseSub_lift,liftOperand] using ih
  | app _ _ ihf ihu => exact .app ihf ihu
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using ih
  | inst _ hk ih => exact .inst ih hk
  | conv _ cv hk ih => exact .conv ih cv hk

/-- At a marked variable the old proof types the operand itself, even
when implicit type rules surround its use beneath other term binders. -/
theorem BodyReads.operand (read : BodyReads n u d pre (.var pre.length) t xs) :
    F1.HasType d (context n) u t := by
  apply remove_locals pre
  simpa [plug, subst, eraseSub] using read.reduct

/-- Forgetting the marks gives the usual typing of the entire reduced call. -/
theorem Reads.reduct (r : Reads n b u d vs t xs) :
    F1.HasType d (context n) (Splice.apps (Subject.inst b u) vs) t := by
  induction r with
  | root body => simpa [Splice.apps,plug,liftOperand,eraseSub_zero,Subject.inst] using body.reduct
  | app _ hv ih => simpa [Splice.apps,List.foldl_append] using F1.HasType.app ih hv
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using ih
  | inst _ hk ih => exact .inst ih hk
  | conv _ cv hk ih => exact .conv ih cv hk


/-- Every F₁ typing of the reduced call has a marked derivation. -/
theorem requests_of_reduct (h : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    ∃ xs, Reads n b u d vs t xs := at_spine h rfl vs rfl

/-- Each list entry is inhabited by the operand in the same outer context.
One declaration serving this list reconstructs the original judgment. -/
theorem Reads.result (read : Reads n b u d vs t xs) (first : F1.FirstContext d) :
    xs.length = occurrences 0 b ∧ (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
    ∀ {p}, F1.HasType [] (context n) u p → (∀ a ∈ xs, Serves p a) →
      F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  induction read with
  | @root d t xs r =>
    obtain ⟨len,each,body⟩ := r.result first
    refine ⟨len,each,?_⟩
    intro p arg use
    have hd := in_kinds (d := d) arg
    exact .app (.lam (F1.Boundary.typing_is_proper hd) (body (F1.Boundary.typing_is_proper arg) use)) hd
  | app _ hv ih =>
    obtain ⟨len,each,replay⟩ := ih first
    refine ⟨len,each,?_⟩
    intro p arg use
    simpa [Splice.apps,List.foldl_append] using F1.HasType.app (replay arg use) hv
  | gen _ ih =>
    obtain ⟨len,each,replay⟩ := ih ⟨inferInstance,first⟩
    refine ⟨len,each,?_⟩
    intro p arg use
    apply F1.HasType.gen
    simpa [context,FreeHeadLowering.bottom] using replay arg use
  | inst _ hk ih =>
    obtain ⟨len,each,replay⟩ := ih first
    exact ⟨len,each,fun arg use => .inst (replay arg use) hk⟩
  | conv _ cv hk ih =>
    obtain ⟨len,each,replay⟩ := ih first
    exact ⟨len,each,fun arg use => .conv (replay arg use) cv hk⟩


/-- Read one closed request per use from a typing of the head reduct.
A common declaration for those requests restores the entire program at its
original result, including its trailing applications. -/
theorem head_requests (first : F1.FirstContext d)
    (h : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    ∃ xs : List Ty, xs.length = occurrences 0 b ∧
      (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧
      ∀ {p}, F1.HasType [] (context n) u p → (∀ a ∈ xs, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t :=
  by
    obtain ⟨xs,read⟩ := requests_of_reduct h
    exact ⟨xs,read.result first⟩

/-- An operand of type p must supply every requested type through the same declaration. -/
def Common (n : Nat) (u : Term) (xs : List Ty) : Prop :=
  ∃ p, F1.HasType [] (context n) u p ∧ ∀ a ∈ xs, Serves p a

private theorem context_wf : WellFormed d (context n) := by
  intro t ht
  exact (List.mem_replicate.mp ht).2 ▸ F1.HasKind.all (F1.HasKind.var rfl)

private theorem serves_self (kp : F1.HasKind [] p .star) : Serves p p := .var rfl kp

/-- Two individually inhabited demands without a common declaration are
distinct and neither can be used as the declaration for the other. -/
theorem incomparable (ha : F1.HasType [] (context n) u a) (hb : F1.HasType [] (context n) u b)
    (bad : ¬ Common n u [a,b]) : a ≠ b ∧ ¬ Serves a b ∧ ¬ Serves b a := by
  have selfA := serves_self (F1.Boundary.typing_is_proper ha)
  have selfB := serves_self (F1.Boundary.typing_is_proper hb)
  have noAB (ab : Serves a b) : False := by
    apply bad
    exact ⟨a,ha,by simpa using And.intro selfA ab⟩
  have noBA (ba : Serves b a) : False := by
    apply bad
    exact ⟨b,hb,by simpa using And.intro ba selfB⟩
  exact ⟨fun eq => noAB (eq ▸ selfB),noAB,noBA⟩

/-- A use of the old declaration can start from a lookup that recovers it. -/
theorem serves_trans (qFirst : F1.HasKind [] q .star) (pq : Serves p q) (qa : Serves q a) :
    Serves p a := by
  have wf : WellFormed [] [q] := by
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact qFirst
  have sub : TypedSub [] [q] [p] Term.var := by
    intro i t look
    cases i with
    | zero => cases look; exact pq
    | succ i => simp at look
  exact typing_subst qa wf sub

private theorem copies_typed (pre : List Ty) (arg : F1.HasType [] (context n) u p) :
    F1.HasType d (pre ++ context n) (liftOperand pre.length u) p := by
  induction pre with
  | nil => exact in_kinds arg
  | cons a pre ih => exact typing_weaken_head ih a

private theorem forget_lookup (pre : List Ty) (i : Nat) (ne : i ≠ pre.length) (p : Ty) (g : List Ty) :
    (pre ++ p :: g)[i]? = (pre ++ g)[eraseRen pre.length i]? := by
  induction pre generalizing i with
  | nil => cases i with | zero => exact (ne rfl).elim | succ i => rfl
  | cons z pre ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (fun eq => ne (congrArg Nat.succ eq))

private theorem from_declaration (h : F1.HasType d g b t) (first : F1.FirstContext d)
    (arg : F1.HasType [] (context n) u p) : ∀ pre, g = pre ++ p :: context n →
    ∃ xs, BodyReads n u d pre b t xs ∧ ∀ a ∈ xs, Serves p a := by
  have kp := F1.Boundary.typing_is_proper arg
  induction h with
  | @var g i a d look hk =>
    intro pre eq
    subst g
    by_cases same : i = pre.length
    · subst i
      have entry : (pre ++ p :: context n)[pre.length]? = some p := by simp
      rw [entry] at look
      cases look
      refine ⟨_,.copy (copies_typed pre arg),?_⟩
      intro a mem
      rcases List.mem_singleton.mp mem with rfl
      exact QuantifiedClients.close_lookup first kp (.var rfl (Shared.closed_kind kp))
    · exact ⟨[],.other same (.var ((forget_lookup pre i same p (context n)) ▸ look) hk),by simp⟩
  | @lam d a g b t hk _ ih =>
    intro pre eq
    subst g
    obtain ⟨xs,r,calls⟩ := ih first (a :: pre) rfl
    exact ⟨xs,.lam hk r,calls⟩
  | app _ _ ihf ihv =>
    intro pre eq
    obtain ⟨xs,hx,cx⟩ := ihf first pre eq
    obtain ⟨ys,hy,cy⟩ := ihv first pre eq
    exact ⟨xs ++ ys,.app hx hy,fun a mem => (List.mem_append.mp mem).elim (cx a) (cy a)⟩
  | @gen q d m t g fq _ ih =>
    intro pre eq
    subst g
    obtain ⟨xs,r,calls⟩ := ih ⟨fq,first⟩ (pre.map (Ty.rename Nat.succ))
      (by simp [context,FreeHeadLowering.bottom,closed_shift kp])
    exact ⟨xs,.gen r,calls⟩
  | inst _ hk ih =>
    intro pre eq
    obtain ⟨xs,r,calls⟩ := ih first pre eq
    exact ⟨xs,.inst r hk,calls⟩
  | conv _ cv hk ih =>
    intro pre eq
    obtain ⟨xs,r,calls⟩ := ih first pre eq
    exact ⟨xs,.conv r cv hk,calls⟩

private theorem replace_domain (body : F1.HasType d (a :: context n) b t)
    (ka : F1.HasKind d a .star) (lookup : F1.HasType d (p :: context n) (.var 0) a) :
    F1.HasType d (p :: context n) b t := by
  have wf : WellFormed d (a :: context n) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ka
    · exact context_wf _ hz
  have sub : TypedSub d (a :: context n) (p :: context n) Term.var := by
    intro i z look
    cases i with
    | zero => cases look; exact lookup
    | succ j => exact .var look (context_wf _ (List.mem_of_getElem? (l := context n) (i := j) look))
  have eq := (VariableSpine.subst_vars b id).trans (rename_id b)
  exact eq ▸ typing_subst body wf sub

private theorem root_common (first : F1.FirstContext d)
    (fn : F1.HasType d (context n) (.lam b) (.arr a t)) (arg : F1.HasType d (context n) u a) :
    ∃ xs, Reads n b u d [] t xs ∧ Common n u xs := by
  obtain ⟨a',t',body,dom,cod⟩ := F1Abstraction.arrow_view fn
  have ka := (F1.conv_wellKinded dom).2
  have src := close_request first (F1.HasType.conv arg dom ka)
  have kp := F1.Boundary.typing_is_proper src
  have lookup := reopen (g := quantify d a' :: context n) (i := 0) first ka (serves_self kp) rfl
  have changed := replace_domain (F1.HasType.conv body cod (F1.conv_wellKinded cod).2) ka lookup
  obtain ⟨xs,read,calls⟩ := from_declaration changed first src [] rfl
  exact ⟨xs,.root read,_,src,calls⟩

private theorem from_original (h : F1.HasType d g m t) (first : F1.FirstContext d) (eqg : g = context n) :
    ∀ vs, m = Splice.apps (.app (.lam b) u) vs →
      ∃ xs, Reads n b u d vs t xs ∧ Common n u xs := by
  induction h with
  | var | lam =>
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,v,rfl⟩ <;>
      simp [List.concat_eq_append,Splice.apps,List.foldl_append] at raw
  | @app d g f a t v hf hv ih _ =>
    subst g
    intro vs raw
    rcases List.eq_nil_or_concat vs with rfl | ⟨ys,w,rfl⟩
    · change f.app v = Term.app (.lam b) u at raw
      obtain ⟨rfl,rfl⟩ := Term.app.inj raw
      exact root_common first hf hv
    · have split : f = Splice.apps (.app (.lam b) u) ys ∧ v = w := by
        simpa [List.concat_eq_append,Splice.apps,List.foldl_append] using raw
      obtain ⟨old,rfl⟩ := split
      obtain ⟨xs,read,shared⟩ := ih first rfl ys old
      exact ⟨xs,by simpa [List.concat_eq_append] using Reads.app read hv,shared⟩
  | @gen q d m t g fq h ih =>
    subst g
    intro vs raw
    obtain ⟨xs,read,shared⟩ := ih ⟨fq,first⟩ (by simp [context,FreeHeadLowering.bottom]) vs raw
    exact ⟨xs,.gen read,shared⟩
  | inst _ hk ih =>
    intro vs raw
    obtain ⟨xs,read,shared⟩ := ih first eqg vs raw
    exact ⟨xs,.inst read hk,shared⟩
  | conv _ cv hk ih =>
    intro vs raw
    obtain ⟨xs,read,shared⟩ := ih first eqg vs raw
    exact ⟨xs,.conv read cv hk,shared⟩

/-- The original call can take this exact type if and only if some typing
of its reduct has jointly serviceable requests. Other typings of the same
reduct may use an incompatible family. -/
theorem original_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t ↔
      ∃ xs, Reads n b u d vs t xs ∧ Common n u xs := by
  refine ⟨fun h => from_original h first rfl vs rfl,?_⟩
  rintro ⟨xs,read,p,arg,use⟩
  exact (read.result first).2.2 arg use

/-- Every marked typing of a critical head's reduct has incompatible requests. -/
theorem critical_no_common (critical : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs))
    (first : F1.FirstContext d) (read : Reads n b u d vs t xs) : ¬ Common n u xs := by
  intro bound
  exact critical.fails ⟨d,context n,t,first,context_wf,(original_iff first).mpr ⟨xs,read,bound⟩⟩

/-- Every critical head has a finite family of genuine operand typings that
no single declaration of that operand serves. The list records multiplicity. -/
theorem critical_family (critical : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs))
    (scope : freeWidth (Splice.apps (inst b u) vs) ≤ n) :
    ∃ xs : List Ty, xs.length = occurrences 0 b ∧
      (∀ a ∈ xs, F1.HasType [] (context n) u a) ∧ ¬ Common n u xs := by
  obtain ⟨t,low⟩ := CriticalHead.common_context
    (critical.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))) scope
  obtain ⟨xs,read⟩ := requests_of_reduct low
  obtain ⟨len,each,_⟩ := read.result (d := []) trivial
  exact ⟨xs,len,each,critical_no_common critical (d := []) trivial read⟩

/-- A nonempty failure has a first request that cannot be added to an
already serviceable prefix. This fixes a genuine member of the original list. -/
private theorem first_failure (good : Common n u done) (bad : ¬ Common n u (done ++ rest)) :
    ∃ before a after, done ++ rest = before ++ a :: after ∧
      Common n u before ∧ ¬ Common n u (before ++ [a]) := by
  induction rest generalizing done with
  | nil => exact (bad (by simpa using good)).elim
  | cons a rest ih =>
    classical
    by_cases more : Common n u (done ++ [a])
    · have still : ¬ Common n u ((done ++ [a]) ++ rest) := by simpa using bad
      simpa using ih more still
    · exact ⟨done,a,rest,rfl,good,more⟩

/-- If the operand has any type, a failed finite family forces a binary
conflict. The second type is the next original request. Every type that
already serves the preceding requests conflicts with it. -/
theorem first_conflict (seed : F1.HasType [] (context n) u s) (bad : ¬ Common n u xs) :
    ∃ before a after, xs = before ++ a :: after ∧ Common n u before ∧
      ∀ {p}, F1.HasType [] (context n) u p → (∀ x ∈ before, Serves p x) →
        ¬ Common n u [p,a] := by
  have empty : Common n u [] := ⟨s,seed,by simp⟩
  obtain ⟨before,a,after,split,previous,fail⟩ := first_failure (rest := xs) empty (by simpa using bad)
  refine ⟨before,a,after,split,previous,?_⟩
  intro p hp uses
  rintro ⟨r,ur,supplies⟩
  apply fail
  refine ⟨r,ur,?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact serves_trans (F1.Boundary.typing_is_proper hp) (supplies p (by simp)) (uses x hx)
  · rcases List.mem_singleton.mp hx with rfl
    exact supplies x (by simp)

/-- With exactly two occurrences, both incompatible types are genuine
requests of the same marked typing of the contractum. -/
theorem critical_two_requests (c : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs))
    (twice : occurrences 0 b = 2) (first : F1.FirstContext d) (read : Reads n b u d vs t xs) :
    ∃ a s, xs = [a,s] ∧ F1.HasType [] (context n) u a ∧
      F1.HasType [] (context n) u s ∧ ¬ Common n u [a,s] := by
  obtain ⟨len,each,_⟩ := read.result first
  have two := len.trans twice
  have split : ∃ a s, xs = [a,s] := ⟨_,_,List.eq_getElem_of_length_eq_two xs two⟩
  obtain ⟨a,s,rfl⟩ := split
  exact ⟨a,s,rfl,each a (by simp),each s (by simp),critical_no_common c first read⟩

/-- Any failure of full collapse has a critical operand with two incompatible
closed F₁ types. For larger counts the first type may summarize earlier uses. -/
theorem exists_conflicting_pair (bad : ∃ m, Omega.Typable m ∧ ¬ F1.Typable m) :
    ∃ b u vs n p a, 2 ≤ occurrences 0 b ∧ CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs) ∧
      F1.HasType [] (context n) u p ∧ F1.HasType [] (context n) u a ∧ ¬ Common n u [p,a] := by
  obtain ⟨b,u,vs,count,c⟩ := CriticalHead.exists_critical_head bad
  let n := max (freeWidth (Splice.apps (inst b u) vs)) (freeWidth u)
  obtain ⟨s,seed⟩ := CriticalHead.common_context c.operand (n := n) (Nat.le_max_right ..)
  obtain ⟨xs,_,each,fail⟩ := critical_family c (n := n) (Nat.le_max_left ..)
  obtain ⟨pre,a,post,rfl,⟨p,hp,use⟩,conflict⟩ := first_conflict seed fail
  exact ⟨b,u,vs,n,p,a,count,c,hp,each a (by simp),conflict hp use⟩

/-- A variable-headed operand, with any number of arguments of its own,
never produces a critical head. The operand and the trailing spine may be open. -/
theorem free_operand_never_critical (b : Term) (i : Nat) (args vs : List Term) :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) (Splice.apps (.var i) args)) vs) := by
  intro c
  let u := Splice.apps (.var i) args
  let n := max (freeWidth (Splice.apps (inst b u) vs)) (freeWidth u)
  obtain ⟨xs,_,each,bad⟩ := critical_family c (n := n) (Nat.le_max_left ..)
  have bot := CriticalHead.free_spine_at_bottom c.operand (n := n) (Nat.le_max_right ..)
  apply bad
  refine ⟨_,bot,?_⟩
  intro a ha
  exact .inst (.var (a := FreeHeadLowering.bottom) (i := 0) rfl (.all (.var rfl)))
    (F1.Boundary.typing_is_proper (each a ha))

end FrontierResearch.Lowering.CriticalDemands
