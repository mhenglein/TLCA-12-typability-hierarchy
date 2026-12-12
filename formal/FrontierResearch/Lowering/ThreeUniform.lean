import FrontierResearch.Lowering.PairExact
import FrontierResearch.Lowering.Sweep

/-! Close a term by abstracting its free variables. The endpoint type
knows which of the resulting domains must be bottom. All other domains
can be instantiated at the declarations of the original open term. -/
namespace FrontierResearch.Lowering.ThreeUniform
open Problem5 Problem5.Omega Subject SubjectPreservation FixedOperator SingleRedex
open NormalHead (Develop)
open RoundPairTyping (Good Head extendTypes fresh good_lam good_app)
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open CriticalDemands (context)
open PairType (code canonical)
open PolymorphicExpansion (well_cons well_shift)

/-- Ignore indices beyond the context. Scope is a separate hypothesis. -/
def env (g : List Ty) (i : Nat) : Ty := g[i]?.getD bottom

def Uniform (m w : Term) : Prop :=
  ∀ {d g}, WellFormed d g → freeWidth m ≤ g.length → Good (env g) w →
    F1.HasType d g m (code (env g) w)

def Closed (k : Nat) : Prop :=
  ∀ {m w}, Sweep.Path k m w → redexes w = 0 → freeWidth m = 0 →
    F1.HasType [] [] m (canonical w)

def Exact (k : Nat) : Prop :=
  ∀ {m w}, Sweep.Path k m w → redexes w = 0 →
    F1.HasType [] (context (freeWidth m)) m (canonical w)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem cons (p : Ty) (g : List Ty) :
    env (p :: g) = extendTypes p (env g) := by
  funext i
  cases i <;> rfl

private theorem bind (g : List Ty) :
    env (.var 0 :: g.map (Ty.rename Nat.succ)) = fresh (env g) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    change (g.map (Ty.rename Nat.succ))[j]?.getD bottom = (env g j).rename Nat.succ
    unfold env
    rw [List.getElem?_map]
    cases g[j]? <;> rfl

private theorem nil : env [] = (fun _ => bottom) := by funext i; simp [env]

private theorem instantiate_fresh (t : Ty) (e : Nat → Ty) (w : Term) :
    instantiate (code (fresh e) w) t = code (extendTypes t e) w := by
  let sub : Nat → Ty := fun | 0 => t | i+1 => .var i
  have h := PairResult.subst_code w bottom Term.var sub
    (v := fresh e) (e := extendTypes t e)
  have idw : subst Term.var w = w := (VariableSpine.subst_vars w id).trans (rename_id w)
  have zero : bottom.subst sub = bottom := rfl
  rw [idw,zero,PairExact.at_bottom,PairExact.at_bottom] at h
  symm
  apply h
  rintro (_|i)
  · rfl
  · change e i = Ty.subst sub (Ty.rename Nat.succ (e i))
    rw [ConversionCore.tySR]
    exact (ConversionCore.tyIdentity _).symm

private theorem body (wf : WellFormed d g) (h : F1.HasType d g (.lam m) (.arr t a)) :
    F1.HasType d (t :: g) m a := by
  obtain ⟨u,v,b,dom,cod⟩ := F1Abstraction.arrow_view h
  obtain ⟨kt,ku⟩ := F1.conv_wellKinded dom
  have val : F1.HasType d (t :: g) (.var 0) u := .conv (.var rfl kt) dom ku
  exact .conv (ParallelHead.replace_parameter b ku wf val) cod (F1.conv_wellKinded cod).2

private theorem peel (wf : WellFormed d g) (kt : F1.HasKind d t .star)
    (ok : Good (env (t :: g)) w) (h : F1.HasType d g (.lam m) (code (env g) (.lam w))) :
    F1.HasType d (t :: g) m (code (env (t :: g)) w) := by
  rw [code] at h
  split at h
  · next hit =>
    have eq : t = bottom := ok.2 0 hit
    subst t
    rw [cons]
    exact body wf h
  · have op := F1.HasType.inst h kt
    change F1.HasType d g (.lam m) (.arr t (instantiate (code (fresh (env g)) w) t)) at op
    rw [instantiate_fresh] at op
    rw [cons]
    exact body wf op

private theorem wrap (p : Sweep.Path k m w) : Sweep.Path k (.lam m) (.lam w) := by
  induction k generalizing m with
  | zero => exact congrArg Term.lam p
  | succ _ ih =>
    obtain ⟨_,s,r⟩ := p
    exact ⟨_,.lam s,ih r⟩

theorem from_closed (closed : Closed k) (p : Sweep.Path k m w) : Uniform m w := by
  intro d g wf width ok
  induction g generalizing m w with
  | nil =>
    have h := closed p ok.1 (Nat.eq_zero_of_le_zero width)
    rw [nil]
    exact CriticalHead.empty_to_kinds (n := 0) h
  | cons t g ih =>
    have tail : WellFormed d g := fun a mem => wf a (List.mem_cons_of_mem _ mem)
    have good : Good (env g) (.lam w) := ⟨ok.1,fun i h => ok.2 (i+1) h⟩
    have fit : freeWidth (.lam m) ≤ g.length := by
      simp only [freeWidth,List.length_cons] at *
      omega
    exact peel tail (wf _ List.mem_cons_self) ok (ih (wrap p) tail fit good)

theorem standard (h : Uniform m w) (nf : redexes w = 0) :
    F1.HasType [] (context (freeWidth m)) m (canonical w) := by
  let g := context (freeWidth m)
  have wf : WellFormed [] g := fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb
  have eq : env g = (fun _ => bottom) := by
    funext i
    simp only [env,g,context,List.getElem?_replicate]
    split <;> rfl
  have good : Good (env g) w := ⟨nf,by simp [eq]⟩
  have typed := h wf (by simp [g,context]) good
  rw [eq] at typed
  exact typed

theorem closed_iff : Closed k ↔ Exact k := by
  refine ⟨fun h _ _ p nf => standard (from_closed h p) nf,?_⟩
  intro h m w p nf cl
  have a := h p nf
  rw [cl] at a
  exact a

theorem uniform_iff : Exact k ↔ ∀ {m w}, Sweep.Path k m w → redexes w = 0 → Uniform m w :=
  ⟨fun h _ _ p _ => from_closed (closed_iff.mpr h) p,
   fun h _ _ p nf => standard (h p nf) nf⟩

theorem two : Exact 2 := by
  rintro m w ⟨a,s,⟨b,t,rfl⟩⟩ nf
  exact PairExact.typing s t nf (Nat.le_refl _)

theorem var (i : Nat) : Uniform (.var i) (.var i) := by
  intro d g wf width _
  have h : g[i]? = some g[i] := List.getElem?_eq_getElem width
  have eq : env g i = g[i] := by simp [env,h]
  rw [code,eq]
  exact .var h (wf _ (List.mem_of_getElem? h))

theorem lam (h : Uniform b B) : Uniform (.lam b) (.lam B) := by
  intro d g wf scope ok
  have width : freeWidth b ≤ g.length + 1 := by
    simp only [freeWidth] at scope
    omega
  rw [code]
  cases hit : calls 0 B with
  | true =>
    have body := h (well_cons kb wf) width (by rw [cons]; exact good_lam ok)
    rw [cons] at body
    exact .lam kb body
  | false =>
    have body := h (well_cons (.var rfl) (well_shift wf .star))
      (by simpa using width) (by rw [bind]; exact RoundPairScope.fresh_good ok hit)
    rw [bind] at body
    exact .gen (.lam (.var rfl) body)

private theorem head (h : Head e a) : code e a = bottom := by
  cases a with
  | var => exact h
  | app => rfl
  | lam => cases h

theorem app (l : Uniform f F) (r : Uniform a A) : Uniform (.app f a) (.app F A) := by
  intro d g wf scope ok
  obtain ⟨good,safe,h⟩ := good_app ok
  have fn := l wf (Nat.max_le.mp scope).1 good
  have arg := r wf (Nat.max_le.mp scope).2 safe
  rw [head h] at fn
  exact .app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg

private theorem substitute (b a : Term) (e : Nat → Ty) :
    code e (inst b a) = code (extendTypes (code e a) e) b := by
  have h := PairResult.subst_code b bottom (one a) Ty.var
    (v := extendTypes (code e a) e) (e := e)
  simp only [ConversionCore.tyIdentity,PairExact.at_bottom] at h
  apply h
  rintro (_|i) <;> rfl

/-- The children's endpoints still determine the right arrow when the
root contracts in the final round. The binder must survive in B. -/
theorem apply_last (l : Uniform f (.lam B)) (r : Uniform a A)
    (used : 0 < occurrences 0 B) : Uniform (.app f a) (inst B A) := by
  intro d g wf width ok
  obtain ⟨gb,ga,safe⟩ := RoundPairSupport.good_beta ok used
  have fn := l wf (Nat.max_le.mp width).1 ⟨gb.1,fun i x => gb.2 (i+1) x⟩
  have arg := r wf (Nat.max_le.mp width).2 ga
  rw [substitute]
  rw [code] at fn
  split at fn
  · next act =>
    rw [head (safe act)] at arg ⊢
    exact .app fn arg
  · have val := F1.HasType.inst fn (F1.Boundary.typing_is_proper arg)
    change F1.HasType d g f (.arr (code (env g) A)
      (instantiate (code (fresh (env g)) B) (code (env g) A))) at val
    rw [instantiate_fresh] at val
    exact .app val arg

end FrontierResearch.Lowering.ThreeUniform
