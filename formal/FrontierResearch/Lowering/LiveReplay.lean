import FrontierResearch.Lowering.ThreeUniform

/-! Pull back a fixed choice of application types along a single parallel
development. The endpoint can still have redexes. -/
namespace FrontierResearch.Lowering.LiveReplay
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator
open NormalHead (Develop)
open RoundPairTyping (extendTypes)
open ThreeUniform (env)
open FreeHeadLowering (bottom)
open PolymorphicExpansion (well_cons)

def output : Ty → Ty
  | .arr _ r => r
  | _ => bottom

def accepts (f a : Ty) : Prop :=
  f = bottom ∨ ∃ p q, f = .arr p q ∧ (a = p ∨ a = bottom)

/-- The extra domain matters only at an outermost lambda. -/
def read (e : Nat → Ty) (p : Ty) : Term → Ty
  | .var i => e i
  | .lam b => .arr p (read (extendTypes p e) bottom b)
  | .app f _ => output (read e bottom f)

def Fits (e : Nat → Ty) (p : Ty) : Term → Prop
  | .var _ => True
  | .lam b => Fits (extendTypes p e) bottom b
  | .app f a => Fits e bottom f ∧ Fits e bottom a ∧
      accepts (read e bottom f) (read e bottom a)

private theorem move (m : Term) (r : Nat → Nat) (eq : ∀ i, e (r i) = (v i : Ty)) :
    read e bottom (rename r m) = read v bottom m ∧
    (Fits e bottom (rename r m) ↔ Fits v bottom m) := by
  induction m generalizing r e v with
  | var i => exact ⟨eq i,Iff.rfl⟩
  | app f a l h =>
    obtain ⟨ef,ff⟩ := l r eq
    obtain ⟨ea,fa⟩ := h r eq
    simp only [rename,read,Fits,ef,ff,ea,fa,and_self]
  | lam b ih =>
    have h := ih (e := extendTypes bottom e) (v := extendTypes bottom v)
      (upRen r) (by rintro (_|i); rfl; exact eq i)
    exact ⟨congrArg (Ty.arr bottom) h.1,h.2⟩

private theorem under (s : Nat → Term) (p : Ty)
    (eq : ∀ i, read e bottom (s i) = v i) :
    ∀ i, read (extendTypes p e) bottom (lift s i) = extendTypes p v i := by
  rintro (_|i)
  · rfl
  · exact (move (s i) Nat.succ (e := extendTypes p e) (v := e) (fun _ => rfl)).1.trans (eq i)

/-- Look through a simultaneous substitution. Each variable can keep
the type of its image. Recover the check at every image actually used. -/
private theorem split_subst (m : Term) (s : Nat → Term)
    (eq : ∀ i, read e bottom (s i) = v i) (ok : Fits e bottom (subst s m)) :
    read e bottom (subst s m) = read v bottom m ∧ Fits v bottom m ∧
      ∀ i, 0 < occurrences i m → Fits e bottom (s i) := by
  induction m generalizing s e v with
  | var j =>
    refine ⟨eq j,trivial,?_⟩
    intro i pos
    by_cases h : i = j
    · subst i; exact ok
    simp [occurrences,h] at pos
  | app f a l h =>
    obtain ⟨ofn,oa,can⟩ := ok
    obtain ⟨ef,ff,sf⟩ := l s eq ofn
    obtain ⟨ea,fa,sa⟩ := h s eq oa
    rw [ef,ea] at can
    refine ⟨congrArg output ef,⟨ff,fa,can⟩,?_⟩
    intro i pos
    change 0 < occurrences i f + occurrences i a at pos
    by_cases yes : 0 < occurrences i f
    · exact sf i yes
    · exact sa i (by omega)
  | lam b ih =>
    obtain ⟨eb,fb,sb⟩ := ih (lift s) (under s bottom eq) ok
    refine ⟨congrArg (Ty.arr bottom) eb,fb,?_⟩
    intro i pos
    exact (move (s i) Nat.succ (e := extendTypes bottom e) (v := e)
      (fun _ => rfl)).2.mp (sb (i+1) pos)

/-- If the whole result is the argument, its outer domain is the one
requested. In every other case, all copies are below the root. -/
private theorem split_beta (b a : Term) (used : 0 < occurrences 0 b)
    (ok : Fits e p (inst b a)) :
    ∃ r, (r = bottom ∨ r = p) ∧ Fits e r a ∧
      Fits (extendTypes (read e r a) e) p b ∧
      read e p (inst b a) = read (extendTypes (read e r a) e) p b := by
  let v := extendTypes (read e bottom a) e
  have agree : ∀ i, read e bottom (one a i) = v i := by rintro (_|i) <;> rfl
  cases b with
  | var i =>
    cases i with
    | zero => exact ⟨p,.inr rfl,ok,trivial,rfl⟩
    | succ j => simp [occurrences] at used
  | app f u =>
    obtain ⟨eq,fb,sa⟩ := split_subst (.app f u) (one a) agree ok
    exact ⟨bottom,.inl rfl,sa 0 used,fb,eq⟩
  | lam b =>
    obtain ⟨eq,fb,sa⟩ := split_subst b (lift (one a)) (under (one a) p agree) ok
    have fa := (move a Nat.succ (e := extendTypes p e) (v := e)
      (fun _ => rfl)).2.mp (sa 1 used)
    exact ⟨bottom,.inl rfl,fa,fb,congrArg (Ty.arr p) eq⟩

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem app (fn : F1.HasType d g f s) (arg : F1.HasType d g a t)
    (can : accepts s t) : F1.HasType d g (.app f a) (output s) := by
  rcases can with rfl | ⟨p,q,rfl,eq⟩
  · exact .app (.inst fn (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
  · rcases eq with rfl|rfl
    · exact .app fn arg
    · cases F1.Boundary.typing_is_proper fn with
      | arr kp _ => exact .app fn (.inst arg kp)

private theorem cons (p : Ty) (g : List Ty) :
    env (p :: g) = extendTypes p (env g) := by funext i; cases i <;> rfl

/-- A successful check at the endpoint gives that very typing to the
source. There is no normal-form or source-typing premise. -/
theorem typing (dev : Develop m w) (wf : WellFormed d g)
    (scope : freeWidth m ≤ g.length) (kp : F1.HasKind d p .star)
    (ok : Fits (env g) p w) : F1.HasType d g m (read (env g) p w) := by
  induction dev generalizing g p with
  | var i =>
    have h : g[i]? = some g[i] := List.getElem?_eq_getElem scope
    have eq : env g i = g[i] := by simp [env,h]
    rw [read,eq]
    exact .var h (wf _ (List.mem_of_getElem? h))
  | lam step ih =>
    rw [read]
    apply F1.HasType.lam kp
    rw [← cons]
    apply ih (well_cons kp wf) (by simp only [freeWidth,List.length_cons] at *; omega) kb
    rw [cons]
    exact ok
  | app df da l r =>
    obtain ⟨ofn,oa,can⟩ := ok
    exact app (l wf (Nat.le_trans (Nat.le_max_left ..) scope) kb ofn)
      (r wf (Nat.le_trans (Nat.le_max_right ..) scope) kb oa) can
  | @beta b B a A _ _ used l r =>
    obtain ⟨q,choice,oa,ob,eq⟩ := split_beta B A used ok
    have kq : F1.HasKind d q .star := by
      rcases choice with rfl|rfl
      · exact kb
      · exact kp
    have arg := r wf (Nat.le_trans (Nat.le_max_right ..) scope) kq oa
    have kt := F1.Boundary.typing_is_proper arg
    rw [eq,← cons]
    apply F1.HasType.app _ arg
    apply F1.HasType.lam kt
    apply l (well_cons kt wf) (by simp only [freeWidth,List.length_cons] at *; omega) kp
    rw [cons]
    exact ob

end FrontierResearch.Lowering.LiveReplay
