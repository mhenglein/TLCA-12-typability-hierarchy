import FrontierResearch.Lowering.RoundPair

/-! A third round for a finite list of self-application calls. The
declaration is closed and independent of the number and types of inputs. -/
namespace FrontierResearch.Lowering.RoundPairSelf
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open SubjectPreservation CriticalDemands

private abbrev unary := Kind.arr .star .star
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- P(F) = ∀X.X → F X. -/
def input (f : Ty) := Ty.all .star (.arr (.var 0) (.app (f.rename Nat.succ) (.var 0)))

/-- ∀F.P(F) → F (P(F)), where F has kind ★ → ★. -/
def scheme : Ty :=
  .all unary (.arr (input (.var 0)) (.app (.var 0) (input (.var 0))))

private theorem indexed (kf : F1.HasKind d f unary) : F1.HasKind d (input f) .star :=
  .all (.arr (.var rfl) (.app (F1.Boundary.kind_rename kf (fun {_ _} h => h)) (.var rfl)))

theorem supply : F1.HasType [] g Term.selfApp scheme := by
  have k : F1.HasKind [unary] (input (.var 0)) .star := indexed (.var rfl)
  apply F1.HasType.gen
  apply F1.HasType.lam k
  have v : F1.HasType [unary] (input (.var 0) :: g.map (Ty.rename Nat.succ)) (.var 0)
      (input (.var 0)) := .var rfl k
  exact .app (.inst v k) v

private theorem package_result (kr : F1.HasKind [.star] r .star) :
    F1.Conv [] .star (.all .star (.arr (.var 0) r)) (input (.abs .star r)) := by
  have up : F1.HasKind [.star,.star] (r.rename (upRen Nat.succ)) .star :=
    F1.Boundary.kind_rename kr (by
      intro i k h
      cases i with
      | zero => exact h
      | succ => exact h)
  have eq : instantiate (r.rename (upRen Nat.succ)) (.var 0) = r := by
    unfold instantiate
    rw [ConversionCore.tySR]
    apply Eq.trans _ (ConversionCore.tyIdentity r)
    congr 1
    funext i
    cases i <;> rfl
  have k : F1.HasKind [.star] (instantiate (r.rename (upRen Nat.succ)) (.var 0)) .star :=
    eq.symm ▸ kr
  have beta := F1.Conv.beta up (F1.HasKind.var (i := 0) (k := .star) (by rfl)) k
  rw [eq] at beta
  exact .all (.arr (.refl (.var rfl)) beta.sym)

private theorem serve (head : F1.HasType [] g f scheme)
    (arg : F1.HasType [] g v bottom ∨
      ∃ r, F1.HasType [] g v (.all .star (.arr (.var 0) r))) :
    ∃ t, F1.HasType [] g (.app f v) t := by
  have use : ∀ F, F1.HasKind [] F unary → F1.HasType [] g v (input F) →
      ∃ t, F1.HasType [] g (.app f v) t := by
    intro F kF hv
    exact ⟨.app F (input F),.app (.inst head kF) hv⟩
  rcases arg with bot | ⟨r,h⟩
  · have idKind : F1.HasKind [] (.abs .star (.var 0)) unary := .abs (.var rfl)
    exact use _ idKind (.inst bot (indexed idKind))
  · have kr : F1.HasKind [.star] r .star := by
      cases F1.Boundary.typing_is_proper h with
      | all body => cases body with | arr _ k => exact k
    have kf : F1.HasKind [] (.abs .star r) unary := .abs kr
    exact use _ kf (.conv h (package_result kr) (indexed kf))

/-- The input may itself need a round before its self-call. -/
def Ready (v : Term) : Prop :=
  ∃ V w, Develop v V ∧ Develop (.app V V) w ∧ redexes w = 0

/-- A variable receiver applied to one call per entry. The last
entry is applied first. Index zero is the shared function. -/
def body : List Term → Term
  | [] => .var 1
  | v :: vs => .app (body vs) (.app (.var 0) (rename Nat.succ v))

def program (vs : List Term) := Term.app (.lam (body vs)) Term.selfApp

private theorem unshift (v : Term) : inst (rename Nat.succ v) Term.selfApp = v := by
  simp only [inst,TermCandidates.subst_rename]
  exact (VariableSpine.subst_vars v id).trans (rename_id _)

private theorem rounds (vs : List Term) (ready : ∀ v ∈ vs, Ready v) :
    ∃ n w, Develop (inst (body vs) Term.selfApp) n ∧ Develop n w ∧
      redexes w = 0 ∧ ∀ b, w ≠ .lam b := by
  induction vs with
  | nil => exact ⟨.var 0,.var 0,.var _,.var _,rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨f,g,first,last,nf,ne⟩ := ih (fun u hu => ready u (by simp [hu]))
    obtain ⟨V,w,step,finish,nw⟩ := ready v (by simp)
    have self : Develop (.app Term.selfApp v) (.app V V) :=
      .beta (.refl (.app (.var 0) (.var 0))) step (by decide)
    change ∃ n w, Develop (.app (inst (body vs) Term.selfApp)
        (.app Term.selfApp (inst (rename Nat.succ v) Term.selfApp))) n ∧ _
    rw [unshift]
    refine ⟨_,_,.app first self,.app last finish,?_,by simp⟩
    cases g with
    | lam b => exact (ne b rfl).elim
    | app | var => unfold redexes; rw [nf,nw]; rfl

/-- Every nonempty batch really does finish in three positive rounds. -/
theorem three (ne : vs ≠ []) (ready : ∀ v ∈ vs, Ready v) :
    ∃ m n w, Develop (program vs) m ∧ Develop m n ∧ Develop n w ∧ redexes w = 0 := by
  obtain ⟨n,w,l,r,nf,_⟩ := rounds vs ready
  have used : 0 < occurrences 0 (body vs) := by
    cases vs with
    | nil => contradiction
    | cons => simp [body,occurrences]; omega
  exact ⟨_,n,w,.beta (.refl _) (.refl _) used,l,r,nf⟩

private theorem bound (v : Term) (vs : List Term) (mem : v ∈ vs) :
    freeWidth v ≤ (vs.map freeWidth).sum := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    have := ih tail
    omega

section
variable (sufficient : ∀ {m V w : Term} {k : Nat}, Develop m V → Develop (.app V V) w →
    redexes w = 0 → freeWidth m ≤ k → F1.HasType [] (context k) m bottom ∨
      ∃ r, F1.HasType [] (context k) m (.all .star (.arr (.var 0) r)))
include sufficient

/-- Each input selects its own unary constructor. The function keeps
one declaration, independent of the other calls and their number. -/
theorem call (ready : Ready v) (width : freeWidth v ≤ k)
    (head : F1.HasType [] (scheme :: context k) f scheme) :
    ∃ t, F1.HasType [] (scheme :: context k) (.app f (rename Nat.succ v)) t := by
  obtain ⟨V,w,first,last,nf⟩ := ready
  apply serve head
  rcases sufficient first last nf width with h | ⟨r,h⟩
  · exact .inl (typing_weaken_head h scheme)
  · exact .inr ⟨r,typing_weaken_head h scheme⟩

/-- One literal declaration types the entire client and its supplier. -/
theorem shared (vs : List Term) (inputs : ∀ v ∈ vs, Ready v ∧ freeWidth v ≤ k+1) :
    F1.HasType [] (context (k+1)) Term.selfApp scheme ∧
    F1.HasType [] (scheme :: context (k+1)) (body vs) bottom := by
  refine ⟨supply,?_⟩
  induction vs with
  | nil => exact .var rfl kb
  | cons v vs ih =>
    have prior := ih (fun u hm => inputs u (by simp [hm]))
    obtain ⟨ready,width⟩ := inputs v (by simp)
    have ks := F1.Boundary.typing_is_proper (supply (g := []))
    obtain ⟨t,ht⟩ := call sufficient ready width (f := .var 0) (.var rfl ks)
    exact .app (.inst prior (.arr (F1.Boundary.typing_is_proper ht) kb)) ht

theorem at_bottom (vs : List Term) (inputs : ∀ v ∈ vs, Ready v ∧ freeWidth v ≤ k+1) :
    F1.HasType [] (context (k+1)) (program vs) bottom := by
  obtain ⟨hd,hb⟩ := shared sufficient vs inputs
  exact .app (.lam (F1.Boundary.typing_is_proper hd) hb) hd

theorem typable (vs : List Term) (ready : ∀ v ∈ vs, Ready v) : F1.Typable (program vs) := by
  let k := (vs.map freeWidth).sum
  have fit : ∀ v ∈ vs, freeWidth v ≤ k+1 := by
    intro v mem
    apply Nat.le_succ_of_le
    exact bound _ _ mem
  have h := at_bottom sufficient vs (fun v mem => ⟨ready v mem,fit v mem⟩)
  exact ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,h⟩
end

end FrontierResearch.Lowering.RoundPairSelf
