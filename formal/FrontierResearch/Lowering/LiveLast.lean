import FrontierResearch.Lowering.LivePrefix

/-! One fixed last argument suffices. Before it is supplied both
copies and a single shared declaration support the same fixed prefix
types, independently of the two terms hidden in the operator. -/
namespace FrontierResearch.Lowering.LiveLast
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator
open ObserverVariable (W K)
open LiveCollapse (D Collapse)
open LiveComponents (B spine)
open FreeHeadLowering (bottom)

private abbrev up := Subject.rename Nat.succ
private abbrev up3 (m : Term) := up (up (up m))
abbrev I := Term.identity
def pair (r s : Term) := Term.lam (.app (.app (.var 0) (up r)) (up s))
def core (f u : Term) :=
  Term.app (.app (.app (.app (.var 0) K) (up3 f)) (pair (.var 2) (.var 1))) (up3 u)
/-- λr s t.t K f (λg.g r s) u, with all binders fresh. -/
def head (f u : Term) := Term.lam (.lam (.lam (core f u)))
def shared (f u : Term) := Term.app (.app (.app Term.selfApp (head f u)) I) I
def copies (f u : Term) := spine (head f u) I

private theorem move (s : Nat → Term) (m : Term) :
    subst (lift s) (up m) = up (subst s m) := by
  rw [up,TermCandidates.subst_rename,TermCandidates.rename_subst]
  rfl

private theorem pop (m r s t : Term) :
    subst (one t) (subst (lift (one s)) (subst (lift (lift (one r))) (up3 m))) = m := by
  rw [up3,move (lift (one r)),move (one r),show subst (one r) (up m) = m from SpliceOmega.inst_rename _ _,
    move,show subst (one s) (up m) = m from SpliceOmega.inst_rename _ _]
  exact SpliceOmega.inst_rename _ _

theorem duplicate (f u : Term) : Step (shared f u) (copies f u) :=
  .left (.left (.beta _ _))

theorem expose (f u : Term) : Steps (copies f u) (.app f u) := by
  apply Steps.cons (.left (.left (.beta _ _)))
  apply Steps.cons (.left (.beta _ _))
  apply Steps.cons (.beta _ _)
  let discarded := subst (one I) (subst (lift (one I))
    (subst (lift (lift (one (head f u)))) (pair (.var 2) (.var 1))))
  change Steps (.app (.app (.app (.app I K)
    (subst (one I) (subst (lift (one I)) (subst (lift (lift (one (head f u)))) (up3 f)))))
    discarded)
    (subst (one I) (subst (lift (one I)) (subst (lift (lift (one (head f u)))) (up3 u))))) _
  rw [pop,pop]
  apply Steps.cons (.left (.left (.left (.beta _ _))))
  apply Steps.cons (.left (.left (.beta _ _)))
  apply Steps.cons (.left (.beta _ _))
  change Steps (.app (inst (up f) discarded) u) _
  rw [SpliceOmega.inst_rename]
  exact .refl _

private theorem kd : F1.HasKind d D .star :=
  .arr (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))
    (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem shift (h : F1.HasType d g m a) :
    F1.HasType (.star :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ) := by
  have out := F1Abstraction.type_subst h (e := .star :: d)
    (s := fun i => .var (i + 1)) (fun {i _} look _ => .var (i := i + 1) look)
  have eq : List.map (Ty.subst (fun i => .var (i + 1))) g =
      List.map (Ty.rename Nat.succ) g :=
    List.map_congr_left (fun t _ => ConversionNormal.substVarRename t Nat.succ)
  rwa [eq, ConversionNormal.substVarRename] at out

private theorem inner (h : F1.HasType d g m a) :
    F1.HasType (.star :: d) (t :: D :: .var 0 :: g.map (Ty.rename Nat.succ)) (up3 m)
      (a.rename Nat.succ) :=
  typing_weaken_head (typing_weaken_head (typing_weaken_head (shift h) _) _) _

private abbrev Q := Ty.arr (.arr (.var 0) (.arr D D)) D

private theorem stored :
    F1.HasType (.star :: d) (t :: D :: .var 0 :: g) (pair (.var 2) (.var 1)) Q := by
  have k : F1.HasKind (.star :: d) (.arr (.var 0) (.arr D D)) .star :=
    .arr (.var rfl) (.arr kd kd)
  exact .lam k (.app (.app (.var rfl k) (.var (i := 3) rfl (.var rfl))) (.var (i := 2) rfl kd))

private theorem use_bottom (hf : F1.HasType d g f bottom) (hu : F1.HasType d g u a) :
    F1.HasType d g (.app f u) bottom :=
  .app (.inst hf (.arr (F1.Boundary.typing_is_proper hu) kb)) hu

def scheme (a : Ty) := Ty.all .star (.arr (.var 0) (a.rename Nat.succ))
def T := scheme (.arr D (.arr bottom bottom))

theorem fixed (hf : F1.HasType d g f p) (hu : F1.HasType d g u q) :
    F1.HasType d g (head f u) T := by
  apply F1.HasType.gen
  apply F1.HasType.lam (.var rfl)
  apply F1.HasType.lam kd
  apply F1.HasType.lam kb
  exact use_bottom (use_bottom (use_bottom
    (use_bottom (.var rfl kb) (IdentityOperator.k_first _ _)) (inner hf)) stored) (inner hu)

private theorem specialize (h : F1.HasType d g v (scheme a)) (k : F1.HasKind d p .star) :
    F1.HasType d g v (.arr p a) := by
  have out := F1.HasType.inst h k
  have eq : instantiate (a.rename Nat.succ) p = a := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity a
  change F1.HasType d g v (.arr p (instantiate (a.rename Nat.succ) p)) at out
  rwa [eq] at out

private theorem self (h : F1.HasType d g v (scheme a)) :
    F1.HasType d g (.app Term.selfApp v) a := by
  have k := F1.Boundary.typing_is_proper h
  have x : F1.HasType d (scheme a :: g) (.var 0) (scheme a) := .var rfl k
  exact .app (.lam k (.app (specialize x k) x)) h

private theorem idD : F1.HasType d g I D :=
  .lam (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))
    (.var rfl (F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])))

/-- Fixed types through the penultimate application. These are the same
for every f and u, and remain valid when both head uses share a type. -/
theorem prefixes (hf : F1.HasType d g f p) (hu : F1.HasType d g u q) :
    let v := head f u
    F1.HasType d g v T ∧
    F1.HasType d g (.app v v) (.arr D (.arr bottom bottom)) ∧
    F1.HasType d g (.app (.app v v) I) (.arr bottom bottom) ∧
    F1.HasType d g (.app (.app Term.selfApp v) I) (.arr bottom bottom) := by
  have op := fixed hf hu
  have fn := self op
  have fn' := F1.HasType.app (specialize op (F1.Boundary.typing_is_proper op)) op
  exact ⟨op,fn',.app fn' idD,.app fn idD⟩

private theorem project (h : F1.HasType d g a W) (hf : F1.HasType d g f p)
    (hz : F1.HasType d g z q) : F1.HasType d g (.app (.app a f) z) p := by
  have select := F1.HasType.inst (.inst h (F1.Boundary.typing_is_proper hf))
    (F1.Boundary.typing_is_proper hz)
  have use : F1.HasType d g a (.arr p (.arr q p)) := by
    simpa [W, instantiate, Ty.subst, liftSub, ConversionCore.tySR, ConversionCore.tyRS,
      ConversionCore.tyIdentity] using select
  exact .app (.app use hf) hz

private theorem compatible (hf : F1.HasType d g f (.arr p q)) (hu : F1.HasType d g u p) :
    F1.HasType d g (head f u) (scheme (.arr D (.arr D q))) := by
  apply F1.HasType.gen
  apply F1.HasType.lam (.var rfl)
  apply F1.HasType.lam kd
  apply F1.HasType.lam kd
  exact .app (project (.app (.var rfl kd) (IdentityOperator.k_first _ _))
    (inner hf) stored) (inner hu)

private theorem restore (h : F1.HasType d g m t) (eq : m = .app f u) :
    F1.HasType d g (shared f u) t := by
  induction h with
  | var | lam => cases eq
  | app hf hu _ _ =>
    cases eq
    exact .app (.app (self (compatible hf hu)) idD) idD
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

/-- Even a shared declaration for the two copies preserves every
judgment. Inputs may be open or share free variables. -/
theorem first (wf : WellFormed d g) :
    (F1.HasType d g (shared f u) t ↔ F1.HasType d g (.app f u) t) ∧
    (F1.HasType d g (copies f u) t ↔ F1.HasType d g (.app f u) t) := by
  have copy := fun h : F1.HasType d g (shared f u) t => typing_step h wf (duplicate f u)
  have out := fun h : F1.HasType d g (copies f u) t => typing_steps h wf (expose f u)
  exact ⟨⟨fun h => out (copy h),fun h => restore h rfl⟩,
    ⟨out,fun h => copy (restore h rfl)⟩⟩

theorem low :
    (F1.Typable (shared f u) ↔ F1.Typable (.app f u)) ∧
    (F1.Typable (copies f u) ↔ F1.Typable (.app f u)) := by
  constructor <;> constructor <;> rintro ⟨d,g,t,ok,wf,h⟩ <;> refine ⟨d,g,t,ok,wf,?_⟩
  · exact (first wf).1.mp h
  · exact (first wf).1.mpr h
  · exact (first wf).2.mp h
  · exact (first wf).2.mpr h

/-- A normal witness uses all three displayed binders exactly once.
The embedded program and the two K subterms need not be linear. -/
def Shape (v : Term) : Prop :=
  freeWidth v = 0 ∧ redexes v = 0 ∧
    ∃ m, v = .lam (.lam (.lam m)) ∧ occurrences 2 m = 1 ∧
      occurrences 1 m = 1 ∧ occurrences 0 m = 1

private theorem shape (sc : freeWidth p = 0) (nf : redexes p = 0) : Shape (head p K) := by
  have move : up p = p := IdentityOperator.ren_same p _ (by intro i hi; omega)
  have uses : ∀ i, occurrences i p = 0 :=
    fun i => OneUnusedSplice.no_far_use p i (by omega)
  refine ⟨?_,?_,core p K,rfl,?_,?_,?_⟩
  · simp only [head,core,up3,move,freeWidth,sc]
    decide
  · simp only [head,core,up3,move,redexes,nf]
    rfl
  all_goals simp only [core,up3,move,occurrences,uses] <;> decide

private theorem supply (h : HasType [] [] p D) : HasType [] [] (head p K) B := by
  let d := [Kind.star]
  let g := [D,D,Ty.var 0]
  have kp : HasKind d D .star := F1.Embedding.hasKind_embed kd
  have select : F1.HasType d g (.app (.var 0) K) W :=
    .app (.var rfl kd) (IdentityOperator.k_first _ _)
  have use : F1.HasType d g (.app (.var 0) K) (.arr D (.arr Q D)) :=
    .inst (.inst select kd) (F1.Boundary.typing_is_proper (stored (t := D) (d := []) (g := [])))
  have op : HasType d g (up3 p) D := by
    have a := PointwiseSource.under_binder h .star
    exact SpliceOmega.typing_rename
      (SpliceOmega.typing_rename (g' := [D,.var 0])
        (SpliceOmega.typing_rename (g' := [.var 0]) a Nat.succ (by simp))
        Nat.succ (fun {_ _} h => h))
      Nat.succ (fun {_ _} h => h)
  exact .gen (.lam (.var rfl) (.lam kp (.lam kp (.app (.app
    (.app (F1.Embedding.hasType_embed use) op) (F1.Embedding.hasType_embed stored))
    (F1.Embedding.hasType_embed (IdentityOperator.k_first d g))))))

def Test (v : Term) :=
  Shape v ∧ HasType [] [] v B ∧ F1.HasType [] [] v T

theorem witness (sc : freeWidth p = 0) (nf : redexes p = 0) (hp : HasType [] [] p D) :
    Test (head p K) := by
  obtain ⟨_,arg⟩ := closed_first (normal_typable nf) sc
  exact ⟨shape sc nf,supply hp,fixed arg (IdentityOperator.k_first [] [])⟩

/-- A single F₁ declaration handles every prefix. Its last domain is
uninhabited in the empty context, hence the final I needs a new choice. -/
theorem boundary (h : Test v) :
    F1.HasType [] [] (.app v v) (.arr D (.arr bottom bottom)) ∧
    F1.HasType [] [] (LivePrefix.stage v I) (.arr bottom bottom) ∧
    F1.HasType [] [] (.app (.app Term.selfApp v) I) (.arr bottom bottom) ∧
    F1.HasType [] [] I D ∧ ¬ F1.HasType [] [] I bottom := by
  have op := h.2.2
  have fn := F1.HasType.app (specialize op (F1.Boundary.typing_is_proper op)) op
  exact ⟨fn,.app fn idD,.app (self op) idD,idD,Inhabitation.no_closed_bottom _⟩

theorem collapse_iff : Collapse ↔
    ∀ v, Test v → F1.Typable (spine v I) := by
  constructor
  · intro all v ok
    have high := LiveComponents.high ok.2.1 (F1.Embedding.hasType_embed idD)
    exact all _ ⟨[],[],W,by simp,high⟩
  · intro test
    apply collapse_iff_applications.mpr
    intro p sc nf _ hp
    exact (low (f := p) (u := K)).2.mp (test _ (witness sc nf hp))

/-- The conclusion remains equivalent with a single declaration
for v before duplication. This does not assert pointwise equivalence
of the two targets for arbitrary v. -/
theorem shared_iff : Collapse ↔
    ∀ v, Test v → F1.Typable (.app (.app (.app Term.selfApp v) I) I) := by
  constructor
  · intro all v ok
    have kb := LocalKinding.proper ok.2.1
    have x : HasType [] [B] (.var 0) B := .var rfl kb
    have fn : HasType [] [B] (.var 0) (.arr B (.arr D (.arr D W))) :=
      .inst x kb
    have dup := HasType.app (.lam kb (.app fn x)) ok.2.1
    have hi : HasType [] [] I D := F1.Embedding.hasType_embed idD
    exact all _ ⟨[],[],W,by simp,.app (.app dup hi) hi⟩
  · intro test
    apply collapse_iff_applications.mpr
    intro p sc nf _ hp
    exact (low (f := p) (u := K)).1.mp (test _ (witness sc nf hp))

end FrontierResearch.Lowering.LiveLast
