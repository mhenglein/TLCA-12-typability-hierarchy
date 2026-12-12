import FrontierResearch.Lowering.LiveGuard
import FrontierResearch.Lowering.RelevantIdentity
import FrontierResearch.Lowering.RelevantSupport
import FrontierResearch.Lowering.OmegaNormalization

/-! With just one use of the outer projection, the non-erasing
operator question is exactly the selected-computation question. -/
namespace FrontierResearch.Lowering.LiveOnce
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open NonErasingControl (nonErasing uses)
open ObserverVariable (W K)
open LiveBound (count)
open Splice (apps G X Y)
open OneUseSpine (CleanArgs)

def One : Prop := ∀ {m}, HasType [] [] (.lam m) (.arr W W) →
  redexes m = 0 → nonErasing (.lam m) = true → occurrences 0 m = 1 →
  F1.HasType [] [] (.lam m) (.arr W W)

def OneAtThree : Prop := ∀ {m}, LiveGuard.AtThree m → occurrences 0 m = 1 →
  F1.HasType [] [] (.lam m) (.arr W W)

open RelevantIdentity (Q056ExactAt IdentityHeadAt q056ExactAt_iff_identityHeadAt)

def Arg (k : Nat) (u : Term) :=
  freeWidth u ≤ k ∧ redexes u = 0 ∧ nonErasing u = true

abbrev Inputs (k : Nat) (vs : List Term) := ∀ v ∈ vs, Arg k v

/-- No mention of the last possible variable lets us drop it. -/
private theorem thin (m : Term) (k : Nat) (sc : freeWidth m ≤ k+1)
    (miss : occurrences k m = 0) : freeWidth m ≤ k := by
  induction m generalizing k with
  | var i =>
    by_cases same : k = i
    · simp [occurrences,same] at miss
    simp only [freeWidth] at sc ⊢
    omega
  | lam b ih =>
    simp only [freeWidth] at sc ⊢
    have := ih (k+1) (by omega) miss
    omega
  | app f u ihf ihu =>
    simp only [occurrences] at miss
    exact Nat.max_le.mpr ⟨ihf k (Nat.max_le.mp sc).1 (by omega),
      ihu k (Nat.max_le.mp sc).2 (by omega)⟩

private theorem unpack (h : CleanArgs k m) (sc : freeWidth m ≤ k+1)
    (nf : redexes m = 0) (ne : nonErasing m = true) :
    ∃ vs, m = apps (.var k) vs ∧ Inputs k vs := by
  induction h with
  | var => exact ⟨[],rfl,by simp [Inputs]⟩
  | @app f u _ miss ih =>
    simp only [redexes] at nf
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ne
    obtain ⟨vs,rfl,ok⟩ := ih (Nat.max_le.mp sc).1 (by omega) l
    refine ⟨vs ++ [u],by simp [apps],?_⟩
    intro v mem
    rcases List.mem_append.mp mem with old | last
    · exact ok _ old
    · cases List.mem_singleton.mp last
      exact ⟨thin _ _ (Nat.max_le.mp sc).2 miss,by omega,r⟩

private theorem zero (sc : freeWidth m ≤ k) (p : Nat) : count k p m = 0 := by
  induction m generalizing k p with
  | var i =>
    have ne : k ≠ i := by simp only [freeWidth] at sc; omega
    simp [count,ne]
  | lam b ih =>
    simp only [freeWidth] at sc
    exact ih (by omega) 0
  | app f u ihf ihu =>
    simp [count,ihf (Nat.max_le.mp sc).1,ihu (Nat.max_le.mp sc).2]

private theorem arity (f : Term) (good : Inputs k vs) :
    count k 0 (apps f vs) = count k vs.length f := by
  induction vs generalizing f with
  | nil => rfl
  | cons u vs ih =>
    have later : Inputs k vs := fun v hv => good _ (.tail _ hv)
    change count k 0 (apps (.app f u) vs) = _
    rw [ih _ later]
    simp [count,zero (good u (.head _)).1]

private theorem used (hf : nonErasing f = true) (good : Inputs k vs) :
    nonErasing (apps f vs) = true := by
  induction vs generalizing f with
  | nil => exact hf
  | cons u vs ih =>
    exact ih (f := .app f u) (by simp [nonErasing,hf,(good u (.head _)).2.2])
      (fun v hv => good _ (.tail _ hv))

private theorem stable (sc : freeWidth m ≤ k) (same : ∀ i, i < k → σ i = .var i) :
    subst σ m = m := by
  induction m generalizing k σ with
  | var i => exact same i sc
  | app f u l r =>
    rw [subst,l (Nat.max_le.mp sc).1 same,r (Nat.max_le.mp sc).2 same]
  | lam b ih =>
    simp only [freeWidth] at sc
    apply congrArg Term.lam
    apply ih (k := k+1) (σ := lift σ) (by omega)
    rintro (_ | i) small
    · rfl
    · simp [lift,same i (by omega),rename]

private theorem select (args : Inputs k (s :: t :: vs))
    (hit : σ k = K) (same : ∀ i, i < k → σ i = .var i) :
    Steps (subst σ (apps (.var k) (s :: t :: vs))) (apps s vs) := by
  have along : ∀ {f w}, Steps (subst σ f) w → Inputs k vs →
      Steps (subst σ (apps f vs)) (apps w vs) := by
    clear args
    induction vs with
    | nil => exact fun h _ => h
    | cons u vs ih =>
      intro f w step good
      apply ih (f := .app f u) (w := .app w u) _ (fun v hv => good _ (.tail _ hv))
      rw [subst,stable (good u (.head _)).1 same]
      exact step.under_app (.refl _)
  apply along (f := .app (.app (.var k) s) t) _ (fun v hv => args _ (.tail _ (.tail _ hv)))
  simp only [subst,hit,stable (args s (.head _)).1 same,stable (args t (.tail _ (.head _))).1 same]
  exact SpliceOmega.selected_reduces_head s t

private theorem toK (src : HasType [] [] m W) : Steps m K := by
  obtain ⟨n,path,nf⟩ := OmegaNormalization.normalizes src (by simp)
  have eq := NormalProducer.normal_at_W (SpliceOmega.typing_steps src (by simp) path) nf
  exact eq ▸ path

private theorem inside (path : Steps f u) (start : f = .lam b) (stop : u = .lam c) :
    Steps b c := by
  induction path generalizing b with
  | refl => cases start; cases stop; exact .refl _
  | cons a _ ih =>
    cases start
    cases a with
    | lam step => exact .cons step (ih rfl stop)

private theorem applyK (src : HasType [] [] (.lam m) (.arr W W)) :
    HasType [] [] (inst m K) W :=
  SpliceOmega.typing_steps (.app src ObserverVariable.K_W) (by simp) (.cons (.beta _ _) (.refl _))

/-- With no result lambda a saturated head would leave a fully
non-erasing term at W. Its normal form would have to be K. -/
theorem noZero (src : HasType [] [] (.lam (apps (.var 0) (s :: t :: vs))) (.arr W W))
    (good : Inputs 0 (s :: t :: vs)) : False := by
  have path := select (σ := one K) good rfl (by simp)
  have h := SpliceOmega.typing_steps (applyK src) (by simp) path
  have ne := used (good s (.head _)).2.2 (vs := vs)
    (k := 0) (fun v hv => good _ (.tail _ (.tail _ hv)))
  exact RelevantSupport.no_projection_reduct ne (toK h)

/-- With one result lambda its body would have to reduce to λy.x.
The computation beneath that first binder cannot erase y. -/
theorem noOne (src : HasType [] [] (.lam (.lam (apps (.var 1) (s :: t :: vs)))) (.arr W W))
    (good : Inputs 1 (s :: t :: vs)) : False := by
  have path := select (σ := lift (one K)) good rfl (by
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl)
  have h := SpliceOmega.typing_steps (applyK src) (by simp) path.under_lam
  have under : Steps (apps s vs) (.lam (.var 1)) := inside (toK h) rfl rfl
  have ne := used (good s (.head _)).2.2 (vs := vs)
    (k := 1) (fun v hv => good _ (.tail _ (.tail _ hv)))
  have bad := (RelevantSupport.support_steps under ne).1
  contradiction

private theorem shortHead (good : Inputs k vs) (n : vs.length ≤ 2) :
    count k 0 (apps (.var k) vs) ≤ 2 := by
  rw [arity _ good]
  simpa [count] using n

private theorem many {vs : List Term} (more : ¬vs.length ≤ 2) :
    ∃ s t tail, vs = s :: t :: tail ∧ tail ≠ [] := by
  match vs with
  | [] | [_] | [_,_] => simp at more
  | s :: t :: v :: vs => exact ⟨_,_,_,rfl,by simp⟩

theorem of_selected (sel : Q056ExactAt) : One := by
  intro m h nf ne once
  have sc : freeWidth m ≤ 1 := by
    have orig := source_scope h
    simp only [freeWidth,List.length_nil] at orig
    omega
  have nb := (Bool.and_eq_true_iff.mp ne).2
  rcases OneUseSpine.one_use_shape h nf once with c | ⟨b,rfl,c⟩ | ⟨b,rfl,c⟩
  · obtain ⟨vs,rfl,good⟩ := unpack c sc nf nb
    by_cases small : vs.length ≤ 2
    · exact LiveGuard.two h nf (shortHead good small)
    obtain ⟨s,t,vs,rfl,_⟩ := many small
    exact (noZero h good).elim
  · simp only [freeWidth] at sc
    obtain ⟨vs,rfl,good⟩ := unpack c (by omega) nf (Bool.and_eq_true_iff.mp nb).2
    by_cases small : vs.length ≤ 2
    · exact LiveGuard.two h nf (shortHead good small)
    obtain ⟨s,t,vs,rfl,_⟩ := many small
    exact (noOne h good).elim
  · simp only [freeWidth] at sc
    obtain ⟨vs,rfl,good⟩ := unpack c (by omega) nf
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp nb).2).2
    by_cases small : vs.length ≤ 2
    · exact LiveGuard.two h nf (shortHead good small)
    obtain ⟨s,t,vs,rfl,pos⟩ := many small
    have gs := good s (.head _)
    have gt := good t (.tail _ (.head _))
    have rest : Inputs 2 vs := fun v hv => good _ (.tail _ (.tail _ hv))
    have fit : Splice.Scoped s t vs := ⟨gs.1,gt.1,fun v hv => (rest v hv).1⟩
    apply (SelectedBranch.lower_iff fit gt.2.1 h).mpr
    exact sel pos gs.2.1 (fun v hv => (rest v hv).2.1) gs.1 (fun v hv => (rest v hv).1)
      (used gs.2.2 rest) ((SpliceOmega.omega_iff fit).mp h).1

private theorem uses_pos (m : Term) (k : Nat) : uses k m = true ↔ 0 < occurrences k m := by
  induction m generalizing k with
  | var i =>
    by_cases eq : k = i
    · simp [uses,occurrences,eq]
    · simp [uses,occurrences,eq,Ne.symm eq]
  | lam b ih => exact ih _
  | app f u ihf ihu => simp [uses,occurrences,ihf,ihu,Nat.add_pos_iff_pos_or_pos]

private theorem counts (h : HasType Splice.D G m X) (ne : nonErasing m = true) :
    occurrences 1 m = 1 := by
  obtain ⟨n,p,nf⟩ := OmegaNormalization.normalizes h (by
    intro a mem
    simp only [G,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact .var rfl)
  exact (RelevantSupport.atomic_counts h ne p nf).1

/-- One call on three arguments suffices for the single-use question.
For a normal s with s I : X, test λr x y.r s y I. -/
def probe (s : Term) := Term.app (.app (.app (.var 2) s) (.var 0)) Term.identity

private theorem probeScope (sc : freeWidth s ≤ 2) : Splice.Scoped s (.var 0) [Term.identity] := by
  refine ⟨sc,by decide,?_⟩
  intro v hv
  cases List.mem_singleton.mp hv
  decide

theorem probe_shape (nf : redexes s = 0) (sc : freeWidth s ≤ 2)
    (ne : nonErasing s = true) (src : HasType Splice.D G (.app s Term.identity) X) :
    LiveGuard.AtThree (.lam (.lam (probe s))) ∧ occurrences 2 (probe s) = 1 := by
  have fit := probeScope sc
  have high := (SpliceOmega.omega_iff fit).mpr ⟨src,Y,.var rfl (.var rfl)⟩
  have x := counts src (by simp [nonErasing,Term.identity,uses,ne])
  have live : uses 1 s = true := by
    apply (uses_pos _ _).mpr
    simp [occurrences,Term.identity] at x
    omega
  refine ⟨⟨?_,?_,?_,high⟩,?_⟩
  · simp only [probe,redexes,nf]
    rfl
  · simp [probe,nonErasing,uses,ne,live,Term.identity]
  · change count 2 0 (probe s) = 3
    simp only [probe,count,zero sc 0,if_true]
    decide
  · simp only [probe,occurrences,OneUnusedSplice.no_far_use _ _ sc,if_true]
    decide

theorem of_three (one : OneAtThree) : IdentityHeadAt := by
  intro s nf sc ne src
  obtain ⟨ok,once⟩ := probe_shape nf sc ne src
  have fit := probeScope sc
  exact ((SpliceFirst.first_iff fit).mp (one ok once)).1

theorem to_three (one : One) : OneAtThree :=
  fun ok once => one ok.2.2.2 ok.1 ok.2.1 once

theorem one_iff : One ↔ Q056ExactAt :=
  ⟨fun one => q056ExactAt_iff_identityHeadAt.mpr (of_three (to_three one)),of_selected⟩

theorem three_iff : OneAtThree ↔ One :=
  ⟨fun h => one_iff.mpr (q056ExactAt_iff_identityHeadAt.mpr (of_three h)),to_three⟩

theorem identity_iff : One ↔ IdentityHeadAt :=
  one_iff.trans q056ExactAt_iff_identityHeadAt

end FrontierResearch.Lowering.LiveOnce
