import FrontierResearch.Lowering.LiveSelector
import FrontierResearch.Lowering.IdentityLookup

/-! Preserve marked declarations in normal terms. The budget counts
arguments of each occurrence separately, including under lambdas. -/
namespace FrontierResearch.Lowering.LiveBound
open Problem5 Problem5.Omega Subject SingleRedex NormalSpine
open ObserverVariable (W K)
open LiveCollapse (D)
open FreeHeadLowering (bottom)
open Splice (apps)

/-- The largest number of arguments taken by occurrence i.
The current term is itself followed by p more arguments. -/
def count (i p : Nat) : Term → Nat
  | .var j => if i = j then p else 0
  | .app f u => max (count i (p+1) f) (count i 0 u)
  | .lam b => count (i+1) 0 b

inductive Chain : Ty → Prop where
  | atom : Chain (.var i)
  | arrow : Chain t → Chain (.arr (.var i) t)

theorem Chain.ordinary (c : Chain t) : ObserverPairs.Ordinary t := by
  induction c with
  | atom => exact .var
  | arrow _ ih => exact .arr .var ih

private theorem ordinary_kind (h : HasKind d a .star) (o : ObserverPairs.Ordinary a) :
    F1.HasKind d a .star := by
  induction o with
  | var => cases h with | var l => exact .var l
  | arr _ _ l r => cases h with | arr a b => exact .arr (l a) (r b)

/-- Each variable is either retyped freely, protected at a type
variable, or retained at W or D. The two selectors have different budgets. -/
inductive Slot (d : List Kind) (n : Nat) : Ty → Ty → Prop where
  | erase : Slot d n a bottom
  | atom : Conv a (.var j) → F1.HasKind d (.var j) .star → Slot d n a (.var j)
  | project : Conv a W → n ≤ 2 → Slot d n a W
  | keep : Conv a D → n ≤ 3 → Slot d n a D

/-- Slots are chosen once for the whole context. -/
def Fits (d : List Kind) (g Γ : List Ty) (m : Term) (p : Nat := 0) : Prop :=
  ∀ {i a}, g[i]? = some a → ∃ b, Γ[i]? = some b ∧ Slot d (count i p m) a b

private theorem Fits.smaller (f : Fits d g Γ m p)
    (le : ∀ i, count i q u ≤ count i p m) : Fits d g Γ u q := by
  intro i a look
  obtain ⟨b,r,choice⟩ := f look
  refine ⟨b,r,?_⟩
  cases choice with
  | erase => exact .erase
  | atom cv k => exact .atom cv k
  | project cv ok => exact .project cv (Nat.le_trans (le i) ok)
  | keep cv ok => exact .keep cv (Nat.le_trans (le i) ok)

private theorem Fits.under (f : Fits d g Γ (.lam m))
    (next : Slot d (count 0 0 m) a b) : Fits d (a :: g) (b :: Γ) m := by
  intro i t look
  cases i with
  | zero => cases look; exact ⟨_,rfl,next⟩
  | succ i => exact f (i := i) (a := t) look

private theorem Fits.shift (f : Fits d g Γ m) :
    Fits (.star :: d) (g.map (Ty.rename Nat.succ)) (Γ.map (Ty.rename Nat.succ)) m := by
  intro i a look
  rw [List.getElem?_map] at look
  obtain ⟨v,l,rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨b,r,c⟩ := f l
  refine ⟨_,Finite.map_getElem? _ r,?_⟩
  cases c with
  | erase => exact .erase
  | project cv ok => exact .project (ConversionNormal.convRename cv Nat.succ) ok
  | keep cv ok => exact .keep (ConversionNormal.convRename cv Nat.succ) ok
  | @atom j cv k =>
    exact .atom (j := j+1) (ConversionNormal.convRename cv Nat.succ)
      (F1.Boundary.kind_rename (r := Nat.succ) k (fun {_ _} h => h))

private theorem wfShift (wf : ProperCtx d g) :
    ProperCtx (.star :: d) (g.map (Ty.rename Nat.succ)) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  exact ProducersSyntax.omega_rename (wf _ hv) (fun {_ _} h => h)

theorem wfCons (k : HasKind d a .star) (wf : ProperCtx d g) : ProperCtx d (a :: g) := by
  intro b hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact k
  · exact wf b old

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem kw : F1.HasKind d W .star :=
  F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])

private def Result (d : List Kind) (Γ : List Ty) (m : Term) (t : Ty) :=
  (∃ a, F1.HasType d Γ m a) ∧ (Chain t → F1.HasType d Γ m t)

private def Rule (m : Term) :=
  ∀ {d g Γ t}, ProperCtx d g → Fits d g Γ m → HasType d g m t → Result d Γ m t

/-- The two fresh type variables used to open W are independent.
The old type declarations move out of their way. -/
private theorem Rule.atW (rule : Rule m) (wf : ProperCtx d g)
    (fit : Fits d g Γ m) (src : HasType d g m W) : F1.HasType d Γ m W := by
  have moved := PointwiseSource.under_binder (PointwiseSource.under_binder src .star) .star
  have h : HasType (.star :: .star :: d)
      ((g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)) m
      (.arr (.var 1) (.arr (.var 0) (.var 1))) :=
    .inst (.inst moved (.var (i := 1) rfl)) (.var (i := 0) rfl)
  exact .gen (.gen ((rule (wfShift (wfShift wf)) (Fits.shift (Fits.shift fit)) h).2
    (.arrow (.arrow .atom))))

private theorem body (h : HasType d g m t) (eq : m = .lam b) :
    ∃ a c, HasKind d a .star ∧ HasType d (a :: g) b c := by
  induction h generalizing b with
  | var | app => cases eq
  | lam k src => cases eq; exact ⟨_,_,k,src⟩
  | @gen q d g _ _ _ ih =>
    obtain ⟨a,c,k,hb⟩ := ih eq
    have fill : LocalSubstitution.Valid (q :: d) d (FiniteClients.oneSub (SpliceOmega.filler q)) :=
      LocalSubstitution.single_valid (SpliceOmega.filler_kind d q)
    have opened := PointwiseSource.substitute_types hb fill
    rw [List.map_cons,SpliceOmega.reopen] at opened
    exact ⟨_,_,LocalKinding.kind_subst k fill,opened⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih eq

private theorem abstraction (ih : Rule m) : Rule (.lam m) := by
  intro d g Γ t wf fit src
  constructor
  · obtain ⟨a,c,k,hb⟩ := body src rfl
    obtain ⟨_,r⟩ := (ih (wfCons k wf) (fit.under .erase) hb).1
    exact ⟨_,.lam kb r⟩
  · intro chain
    cases chain with
    | atom =>
      rcases NormalInversion.lambda_normal_shape src .var with
        ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> cases eq
    | arrow next =>
      cases LocalKinding.proper src with
      | arr ka kb =>
        have k := ordinary_kind ka .var
        have hb := IdentityLookup.body_at_arrow src wf ka kb
        exact .lam k ((ih (wfCons ka wf) (fit.under (.atom .refl k)) hb).2 next)

/-- Pull an Fω judgment back through a term renaming. We use the
special case removing the unused binder in λ_.e. -/
private theorem pull (h : HasType d g raw t) :
    ∀ (m : Term) (r : Nat → Nat) (out : List Ty), raw = rename r m →
      (∀ i, ∀ {a}, g[r i]? = some a → out[i]? = some a) → HasType d out m t := by
  induction h with
  | var look k =>
    intro m r out eq env
    cases m with
    | var => cases eq; exact .var (env _ look) k
    | app | lam => cases eq
  | lam k _ ih =>
    intro m r out eq env
    cases m with
    | var | app => cases eq
    | lam m =>
      cases eq
      apply HasType.lam k
      apply ih m (upRen r) _ rfl
      intro i a look
      cases i with
      | zero => exact look
      | succ i => exact env i look
  | app _ _ l r =>
    intro m s out eq env
    cases m with
    | var | lam => cases eq
    | app f u =>
      cases eq
      exact .app (l f s out rfl env) (r u s out rfl env)
  | gen _ ih =>
    intro m r out eq env
    apply HasType.gen
    apply ih m r _ eq
    intro i a look
    rw [List.getElem?_map] at look ⊢
    obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp look
    exact Option.map_eq_some_iff.mpr ⟨_,env i l,rfl⟩
  | inst _ k ih => exact fun m r out eq env => .inst (ih m r out eq env) k
  | conv _ cv k ih => exact fun m r out eq env => .conv (ih m r out eq env) cv k

private structure Ready (d : List Kind) (g Γ : List Ty) (m : Term) : Prop where
  any : ∃ a, F1.HasType d Γ m a
  atChain : ∀ {t}, HasType d g m t → Chain t → F1.HasType d Γ m t
  atW : HasType d g m W → F1.HasType d Γ m W

/-- Collect the induction hypotheses for each argument, retaining
access to any other source judgment the selector proof may need. -/
private theorem collect {vs : List Term} (args : ∀ u ∈ vs, Rule u)
    (wf : ProperCtx d g) (fit : Fits d g Γ (apps f vs)) (src : HasType d g (apps f vs) t) :
    (∃ a, HasType d g f a) ∧ Fits d g Γ f vs.length ∧ ∀ u ∈ vs, Ready d g Γ u := by
  induction vs generalizing f with
  | nil => exact ⟨⟨_,src⟩,fit,by simp⟩
  | cons u vs ih =>
    obtain ⟨⟨_,call⟩,fn,tail⟩ := ih (f := .app f u) (fun v mem => args v (.tail _ mem)) fit src
    obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands call
    have ok : Fits d g Γ u := Fits.smaller fn (fun _ => Nat.le_max_right _ _)
    refine ⟨⟨_,op⟩,Fits.smaller fn (fun _ => Nat.le_max_left _ _),?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | more
    · have pass : Rule v := args v (.head _)
      exact ⟨(pass wf ok arg).1, fun h => (pass wf ok h).2, Rule.atW pass wf ok⟩
    · exact tail _ more

private theorem flexible (vs : List Term) (hf : F1.HasType d Γ f bottom)
    (args : ∀ u ∈ vs, Ready d g Γ u) : F1.HasType d Γ (apps f vs) bottom := by
  induction vs generalizing f with
  | nil => exact hf
  | cons u vs ih =>
    obtain ⟨_,hu⟩ := (args u (.head _)).any
    exact ih (.app (.inst hf (.arr (F1.Boundary.typing_is_proper hu) kb)) hu)
      (fun v mem => args v (.tail _ mem))

private theorem headed (vs : List Term) (head : Headed i f) : Headed i (apps f vs) := by
  induction vs generalizing f with
  | nil => exact head
  | cons u vs ih => exact ih (.app head)

/-- Instantiate a projection at the actual selected and unused types. -/
private theorem choose (w : F1.HasType d Γ m W) (ka : F1.HasKind d a .star)
    (kb : F1.HasKind d b .star) : F1.HasType d Γ m (.arr a (.arr b a)) := by
  simpa [W,instantiate,Ty.subst,liftSub,ConversionCore.tySR,ConversionCore.tyRS,
    ConversionCore.tyIdentity] using F1.HasType.inst (.inst w ka) kb

private theorem selected (w : F1.HasType d Γ m W) (e : F1.HasType d Γ x a)
    (f : F1.HasType d Γ y b) : F1.HasType d Γ (.app (.app m x) y) a :=
  .app (.app (choose w (F1.Boundary.typing_is_proper e) (F1.Boundary.typing_is_proper f)) e) f

private theorem notAtom (h : HasType d g (.lam m) (.var i)) : False := by
  rcases NormalInversion.lambda_normal_shape h .var with
    ⟨_,_,eq⟩ | ⟨_,_,eq⟩ <;> cases eq

/-- The ordinary result of K is forced to be A → B → A.
This transfers it to any term already checked at W. -/
private theorem recoverK (wf : ProperCtx d g) (h : HasType d g K t)
    (w : F1.HasType d Γ m W) (c : Chain t) : F1.HasType d Γ m t := by
  cases c with
  | atom => exact (notAtom h).elim
  | @arrow t i rest =>
    cases LocalKinding.proper h with
    | arr ka kb =>
      have first := IdentityLookup.body_at_arrow h wf ka kb
      cases rest with
      | atom => exact (notAtom first).elim
      | arrow tail =>
        cases kb with
        | arr k2 k3 =>
          have last := IdentityLookup.body_at_arrow first (wfCons ka wf) k2 k3
          obtain ⟨_,covered⟩ := atomic_head last (i := 1) .var rfl (Conv.refl (a := .var i))
          have eq := covered.exact_type .var tail.ordinary
          cases eq
          exact choose w (ordinary_kind ka .var) (ordinary_kind k2 .var)

private theorem delayed (wf : ProperCtx d g) (h : HasType d g (.lam (rename Nat.succ x)) t)
    (w : F1.HasType d Γ m W) (arg : Ready d g Γ x) (c : Chain t) :
    F1.HasType d Γ (.app m x) t := by
  cases c with
  | atom => exact (notAtom h).elim
  | arrow tail =>
    cases LocalKinding.proper h with
    | arr ka kb =>
      have hx := IdentityLookup.body_at_arrow h wf ka kb
      have used := arg.atChain (pull hx x Nat.succ g rfl (fun _ _ look => look)) tail
      exact .app (choose w (F1.Boundary.typing_is_proper used) (ordinary_kind ka .var)) used

/-- A head at W or a head at D supplied its first argument can
be replaced by K, with all later applications left intact. -/
private inductive Project (i : Nat) : Ty → Term → Term → Prop where
  | here : Project i W (.var i) K
  | after : Project i D (.app (.var i) u) K
  | more : Project i a f f' → Project i a (.app f u) (.app f' u)

private theorem Project.shift (p : Project i a m n) : Project i (a.rename Nat.succ) m n := by
  induction p with
  | here => exact .here
  | after => exact .after
  | more _ ih => exact .more ih

private theorem projectSource (h : HasType d g m t) (look : g[i]? = some a)
    (cv : Conv a b) (p : Project i b m n) : HasType d g n t := by
  induction h generalizing i a b n with
  | var l k =>
    cases p
    cases Option.some.inj (look.symm.trans l)
    exact .conv (F1.Embedding.hasType_embed (IdentityOperator.k_first _ _)) cv.sym k
  | lam => cases p
  | app f u ih _ =>
    cases p with
    | after => exact (LiveSelector.first (.app f u) look cv).2
    | more r => exact .app (ih look cv r) u
  | gen _ ih =>
    exact .gen (ih (Finite.map_getElem? (Ty.rename Nat.succ) look)
      (ConversionNormal.convRename cv Nat.succ) p.shift)
  | inst _ k ih => exact .inst (ih look cv p) k
  | conv _ e k ih => exact .conv (ih look cv p) e k

private theorem plain (vs : List Term) (wf : ProperCtx d g)
    (src : HasType d g (apps f vs) t)
    (args : ∀ u ∈ vs, Ready d g Γ u)
    (look : g[i]? = some a) (cv : Conv a b) (p : Project i b f K)
    (w : F1.HasType d Γ f W)
    (cap : vs.length ≤ 2) : Result d Γ (apps f vs) t := by
  match vs with
  | [] => exact ⟨⟨_,w⟩,recoverK wf (projectSource src look cv p) w⟩
  | [x] =>
    have arg := args x (by simp)
    obtain ⟨_,hx⟩ := arg.any
    have k := projectSource src look cv (.more p)
    have e := SpliceOmega.typing_steps k wf (.cons (.beta _ _) (.refl _))
    exact ⟨⟨_,.app (choose w (F1.Boundary.typing_is_proper hx) kb) hx⟩,delayed wf e w arg⟩
  | [x,y] =>
    have arg := args x (by simp)
    obtain ⟨_,hx⟩ := arg.any
    obtain ⟨_,hy⟩ := (args y (by simp)).any
    have k := projectSource src look cv (.more (.more p))
    have e : HasType d g x t := by
      apply SpliceOmega.typing_steps k wf
      apply Steps.cons (.left (.beta _ _))
      apply Steps.cons (.beta _ _)
      change Steps (inst (rename Nat.succ x) y) x
      rw [SpliceOmega.inst_rename]
      exact .refl _
    exact ⟨⟨_,selected w hx hy⟩,fun c => selected w (arg.atChain e c) hy⟩
  | _ :: _ :: _ :: _ => simp at cap

private theorem firstInput (h : HasType d g (apps (.app (.var i) u) rest) t)
    (look : g[i]? = some a) (cv : Conv a D) : HasType d g u W := by
  have op : ∀ {f t}, HasType d g (apps f rest) t → ∃ s, HasType d g f s := by
    clear h
    intro f t src
    induction rest generalizing f with
    | nil => exact ⟨_,src⟩
    | cons v vs ih =>
      obtain ⟨_,call⟩ := ih (f := .app f v) src
      obtain ⟨_,_,left,_⟩ := ApplicationResultRead.operands call
      exact ⟨_,left⟩
  obtain ⟨_,hu⟩ := op h
  exact (LiveSelector.first hu look cv).1

private theorem selector (vs : List Term) (wf : ProperCtx d g)
    (src : HasType d g (apps (.var i) vs) t)
    (args : ∀ u ∈ vs, Ready d g Γ u)
    (look : g[i]? = some a) (cv : Conv a D) (here : Γ[i]? = some D)
    (cap : vs.length ≤ 3) : Result d Γ (apps (.var i) vs) t := by
  have h : F1.HasType d Γ (.var i) D := .var here (.arr kw kw)
  match vs with
  | [] =>
    exact ⟨⟨_,h⟩,fun c => (LiveSelector.bare src look cv c.ordinary).elim⟩
  | u :: rest =>
    have w : F1.HasType d Γ (.app (.var i) u) W :=
      .app h ((args u (.head _)).atW (firstInput (rest := rest) src look cv))
    exact plain rest wf src (fun x hx => args x (.tail _ hx)) look cv .after w
      (Nat.le_of_succ_le_succ cap)

private theorem spine (i : Nat) (vs : List Term) (args : ∀ u ∈ vs, Rule u) :
    Rule (apps (.var i) vs) := by
  intro d g Γ t wf fit src
  obtain ⟨⟨_,head⟩,atHead,inputs⟩ := collect args wf fit src
  have scope : i + 1 ≤ g.length := source_scope head
  have look := List.getElem?_eq_getElem (l := g) (show i < g.length from scope)
  obtain ⟨_,here,mode⟩ := atHead look
  simp only [count,if_true] at mode
  cases mode with
  | erase =>
    have low := flexible vs (.var here kb) inputs
    exact ⟨⟨_,low⟩,fun c => .inst low (ordinary_kind (LocalKinding.proper src) c.ordinary)⟩
  | atom cv k =>
    obtain ⟨eq,reach⟩ := atomic_head src (headed vs .var) look cv
    rw [eq]
    refine ⟨⟨_,.var here k⟩,?_⟩
    intro c
    rw [← reach.exact_type .var c.ordinary]
    exact .var here k
  | project cv cap => exact plain vs wf src inputs look cv .here (.var here kw) cap
  | keep cv cap => exact selector vs wf src inputs look cv here cap

/-- Traverse a normal spine once. A lambda can only occur with
an empty list of pending arguments. -/
private theorem descend (m : Term) (nf : redexes m = 0) (vs : List Term)
    (args : ∀ u ∈ vs, Rule u) (ok : ∀ b, m = .lam b → vs = []) :
    Rule (apps m vs) := by
  induction m generalizing vs with
  | var i => exact spine i vs args
  | lam m ih =>
    cases ok m rfl
    exact abstraction (ih nf [] (by simp) (by simp))
  | app f u ihf ihu =>
    simp only [redexes] at nf
    apply ihf (by omega) (u :: vs)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | rest
      · exact ihu (by omega) [] (by simp) (by simp)
      · exact args _ rest
    · rintro b rfl
      change 1 + redexes (.lam b) + redexes u = 0 at nf
      omega

private theorem normal (nf : redexes m = 0) : Rule m :=
  descend m nf [] (by simp) (by simp)

/-- No restriction on the kinds used in the source derivation. -/
theorem lower (wf : ProperCtx d g) (fit : Fits d g Γ m) (nf : redexes m = 0)
    (h : HasType d g m t) : ∃ a, F1.HasType d Γ m a :=
  (normal nf wf fit h).1

theorem chain (wf : ProperCtx d g) (fit : Fits d g Γ m) (nf : redexes m = 0)
    (h : HasType d g m t) (c : Chain t) : F1.HasType d Γ m t :=
  (normal nf wf fit h).2 c

theorem projection (wf : ProperCtx d g) (fit : Fits d g Γ m) (nf : redexes m = 0)
    (h : HasType d g m W) : F1.HasType d Γ m W :=
  Rule.atW (normal nf) wf fit h

end FrontierResearch.Lowering.LiveBound
