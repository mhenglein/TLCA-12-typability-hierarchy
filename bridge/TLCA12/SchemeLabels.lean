import TLCA12.SchemeSplit
import TLCA12.SchemeDetector

/-!
Finite interpolation up to conversion at closed target types.
We combine tests on dependent pairs of letters by finite products.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {X : Type} {D : Alphabet X} {r : Nat} {u v : List X}

def Detector.either (M N : Detector D) := (M.neg.both N.neg).neg

theorem Detector.eitherRun (M N : Detector D) (u : List X) :
    (M.either N).run u = (M.run u,N.run u) := runPair M.move N.move u M.start N.start

def Cuts (D : Alphabet X) (ys ns : List (List X)) :=
  ∃ M : Detector D, (∀ u ∈ ys, M.yes (M.run u)) ∧ (∀ v ∈ ns, M.no (M.run v))

theorem combine {ys ns : List (List X)}
    (h : ∀ u ∈ ys, Cuts D [u] ns) : Cuts D ys ns := by
  induction ys with
  | nil => exact ⟨(alwaysYes D).neg,by simp,fun _ _ => trivial⟩
  | cons u ys ih =>
    obtain ⟨M,m,neg⟩ := h u List.mem_cons_self
    obtain ⟨N,n,neg'⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨M.either N,?_,?_⟩
    · intro v hv
      rw [Detector.eitherRun]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl (m _ List.mem_cons_self)
      · exact Or.inr (n _ hv)
    · intro v hv
      rw [Detector.eitherRun]
      exact ⟨neg v hv,neg' v hv⟩

def voidMachine (D : Alphabet X) (r : Nat) : Machine D r where
  Q := Unit
  enum := [()]
  all _ := by simp
  start := ()
  move _ _ := ()
  swap _ _ _ _ := rfl
  label _ := none
  fits _ _ h := by contradiction
  keep _ _ _ h := by contradiction

noncomputable def attach (M : Detector D) (F : Machine D r)
    (A : Con [] .star) (a : A.Fits r) : Machine D r := by
  classical
  let label (z : M.Q × F.Q) :=
    if M.yes z.1 then some A else if M.no z.1 then F.label z.2 else none
  refine ⟨M.Q × F.Q,_,together _ _ M.all F.all,(M.start,F.start),
    (fun z x => (M.move z.1 x,F.move z.2 x)),
    (fun z x y e => Prod.ext (M.swap _ _ _ e) (F.swap _ _ _ e)),label,?_,?_⟩
  · intro z B h
    unfold label at h
    split at h
    · cases h; exact a
    · split at h
      · exact F.fits _ _ h
      · contradiction
  · intro z x B h
    unfold label at h ⊢
    split at h
    next e =>
      cases h
      exact ite_eq_left (M.keepYes _ x e)
    next =>
      split at h
      next e =>
        have n := M.keepNo _ x e
        rw [ite_eq_right (fun f => M.disjoint _ f n),ite_eq_left n]
        exact F.keep _ _ _ h
      next => contradiction

theorem picked (M : Detector D) (F : Machine D r)
    (A : Con [] .star) (a : A.Fits r) (h : M.yes (M.run u)) :
    (attach M F A a).read u = some A := by
  simp only [Machine.read,attach,runPair]
  exact ite_eq_left h

theorem skipped (M : Detector D) (F : Machine D r)
    (A : Con [] .star) (a : A.Fits r) (h : M.no (M.run u)) :
    (attach M F A a).read u = F.read u := by
  simp only [Machine.read,attach,runPair]
  unfold Detector.run at h
  rw [ite_eq_right (fun e => M.disjoint _ e h),ite_eq_left h]

abbrev Requests (X : Type) := List (List X × Con [] .star)

def Interpolates (D : Alphabet X) (r : Nat) (ts : Requests X) :=
  ∃ (V : List Kind) (S : Action D r V) (P : Con V .star), P.Fits r ∧
    ∀ u A, (u,A) ∈ ts → (S.run u P).Conv (A.ren (fromEmpty V))

variable [DecidableEq X] {ts : Requests X}

def Consistent (D : Alphabet X) (ts : Requests X) :=
  ∀ u A, (u,A) ∈ ts → ∀ v B, (v,B) ∈ ts → Compatible D u v → A.Conv B

theorem required (h : Interpolates D r ts) : Consistent D ts := by
  obtain ⟨V,S,P,_,f⟩ := h
  intro u A hu v B hv e
  have eq := join e S P (A := A) (B := B) (f u A hu) (f v B hv)
  let σ : KSub V [] := fun ⦃j⦄ _ => Con.dummy [] j
  have un (T : Con [] .star) : (T.ren (fromEmpty V)).sub σ = T := by
    rw [Con.ren_sub]
    have same : (fun ⦃j⦄ (x : KVar [] j) => σ (fromEmpty V x)) = KSub.identity := by
      funext j x
      cases x
    rw [same,Con.sub_id]
  have out := eq.sub σ
  rwa [un,un] at out

theorem cuts (ys ns : List (List X)) (h : ∀ u ∈ ys, ∀ v ∈ ns, ¬ Compatible D v u) :
    Cuts D ys ns := by
  apply combine
  intro u hu
  obtain ⟨M,a,b⟩ := detector (h u hu)
  exact ⟨M,by simpa using a,b⟩

/-- Split one conversion class of labels from all the other classes. -/
private theorem colour
    (coh : Consistent D ts) (A : Con [] .star) :
    ∃ M : Detector D, ∀ u B, (u,B) ∈ ts →
      (A.Conv B → M.yes (M.run u)) ∧ (¬ A.Conv B → M.no (M.run u)) := by
  classical
  let ys := (ts.filter fun z => decide (A.Conv z.2)).map Prod.fst
  let ns := (ts.filter fun z => decide (¬ A.Conv z.2)).map Prod.fst
  have clash : ∀ u ∈ ys, ∀ v ∈ ns, ¬ Compatible D v u := by
    intro u hu v hv e
    obtain ⟨⟨_,B⟩,p,rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨_,C⟩,q,rfl⟩ := List.mem_map.mp hv
    simp only [List.mem_filter,decide_eq_true_eq] at p q
    exact q.2 (p.2.trans (coh _ _ q.1 _ _ p.1 e).symm)
  obtain ⟨M,yes,no⟩ := cuts ys ns clash
  refine ⟨M,fun u B h => ⟨?_,?_⟩⟩
  · intro e
    exact yes u (List.mem_map.mpr ⟨(u,B),List.mem_filter.mpr ⟨h,decide_eq_true e⟩,rfl⟩)
  · intro e
    exact no u (List.mem_map.mpr ⟨(u,B),List.mem_filter.mpr ⟨h,decide_eq_true e⟩,rfl⟩)

/-- Compile all observations to one finite state space. At each stage
the head's entire class wins, and other labels use the previous machine. -/
theorem labelMachine
    (fit : ∀ u A, (u,A) ∈ ts → A.Fits r) (coh : Consistent D ts) :
    ∃ F : Machine D r, ∀ u A, (u,A) ∈ ts → ∃ B, F.read u = some B ∧ B.Conv A := by
  classical
  induction ts with
  | nil => exact ⟨voidMachine D r,by simp⟩
  | cons hd ts ih =>
    obtain ⟨w,T⟩ := hd
    have ok := fit w T List.mem_cons_self
    obtain ⟨M,p⟩ := colour coh T
    obtain ⟨F,h⟩ := ih (fun u A e => fit u A (List.mem_cons_of_mem _ e))
      (fun u A a v B b => coh u A (List.mem_cons_of_mem _ a) v B (List.mem_cons_of_mem _ b))
    refine ⟨attach M F T ok,?_⟩
    intro u A hu
    by_cases e : T.Conv A
    · exact ⟨T,picked M F T ok ((p _ _ hu).1 e),e⟩
    · rw [skipped M F T ok ((p _ _ hu).2 e)]
      rcases List.mem_cons.mp hu with eq | mem
      · cases eq; exact (e (.refl _)).elim
      · exact h u A mem

/-- Necessary and sufficient conditions for any finite list of closed
observations, with no change in the order budget. -/
theorem interpolation (D : Alphabet X) (fit : ∀ u A, (u,A) ∈ ts → A.Fits r) :
    Interpolates D r ts ↔ Consistent D ts := by
  refine ⟨required,?_⟩
  intro coh
  obtain ⟨M,out⟩ := labelMachine fit coh
  obtain ⟨V,S,P,p,read⟩ := M.realize
  refine ⟨V,S,P,p,?_⟩
  intro u A e
  obtain ⟨B,eq,h⟩ := out u A e
  rw [read u B eq]
  exact h.ren (fromEmpty V)

end TLCA12.Scheme
