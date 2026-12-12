import FrontierResearch.Lowering.LiveReplay
import FrontierResearch.Lowering.ThreeRoot

/-! Type a self-application before its operand finishes. Only the two
uses of the shared declaration can choose different instances. -/
namespace FrontierResearch.Lowering.LiveSelf
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator
open NormalHead (Develop)
open FreeHeadLowering (bottom)
open CriticalDemands (context)
open BatchSpec (Limits Once Active Returns)
open LiveReplay (Fits read)
open RoundPairTyping (extendTypes)
open Sweep (Path step)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem wf (n : Nat) : WellFormed d (context n) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb

private def mark (i : Nat) (p : Ty) (j : Nat) := if j = i then p else bottom

private theorem shift (i : Nat) (p : Ty) :
    extendTypes bottom (mark i p) = mark (i+1) p := by
  funext j
  cases j <;> simp [extendTypes,mark]

/-- A return type other than ⊥ is safe when a second argument and a
nested result are both excluded. Otherwise even chains can return ⊥. -/
private theorem check (active : Active v) (ret : r ≠ bottom → Returns v)
    (nf : redexes b = 0) (lim : Limits v i b) (x : Ty) :
    Fits (mark i (.arr x r)) bottom b ∧
    ((∀ c, b ≠ .lam c) → b ≠ .var i → (Returns v → ¬ Once i b) →
      read (mark i (.arr x r)) bottom b = bottom) := by
  induction b generalizing i with
  | var j =>
    refine ⟨trivial,fun _ ne _ => ?_⟩
    exact if_neg (fun h => ne (congrArg Term.var h))
  | lam c ih =>
    rw [Fits,shift]
    exact ⟨(ih (i := i+1) nf lim).1,fun ne => (ne c rfl).elim⟩
  | app f a l h =>
    unfold redexes at nf
    obtain ⟨lf,la,one,call⟩ := lim
    obtain ⟨ff,hf⟩ := l (by omega) lf
    obtain ⟨fa,ha⟩ := h (by omega) la
    by_cases eq : f = .var i
    · subst f
      obtain ⟨ne,no,nest⟩ := call rfl active
      have head : read (mark i (.arr x r)) bottom (.var i) = .arr x r := by simp [LiveReplay.read,mark]
      refine ⟨⟨ff,fa,.inr ⟨_,_,head,.inr (ha ne no nest)⟩⟩,?_⟩
      intro _ _ stop
      rw [LiveReplay.read,head,LiveReplay.output]
      exact Classical.byContradiction fun bad => stop (ret bad) ⟨a,rfl⟩
    · have neu : ∀ c, f ≠ .lam c := by
        rintro c rfl
        change 1 + redexes (.lam c) + redexes a = 0 at nf
        omega
      have head := hf neu eq one
      refine ⟨⟨ff,fa,.inl head⟩,fun _ _ _ => ?_⟩
      rw [LiveReplay.read,head]
      rfl

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

private theorem operator (dev : Develop a (.lam b)) (nf : redexes b = 0)
    (act : Active (.lam b)) (lim : Limits (.lam b) 0 b)
    (kx : F1.HasKind d x .star) (kr : F1.HasKind d r .star)
    (ret : r ≠ bottom → Returns (.lam b)) (scope : freeWidth a ≤ n) :
    F1.HasType d (context n) a
      (.arr (.arr x r) (read (mark 0 (.arr x r)) bottom b)) := by
  have eq : extendTypes (.arr x r) (ThreeUniform.env (context n)) = mark 0 (.arr x r) := by
    funext i
    cases i with
    | zero => rfl
    | succ j =>
      change (context n)[j]?.getD bottom = bottom
      by_cases near : j < n <;> simp [context,near]
  have ok : Fits (ThreeUniform.env (context n)) (.arr x r) (.lam b) := by
    rw [Fits,eq]
    exact (check act ret nf lim x).1
  have h := LiveReplay.typing dev (wf n) (by simpa [context] using scope) (.arr kx kr) ok
  rw [LiveReplay.read,eq] at h
  exact h

private theorem close (typed : F1.HasType [] (context n) a p) (self : SelfSpec.AcceptsSelf p) :
    F1.Typable (.app Term.selfApp a) := by
  have kp := F1.Boundary.typing_is_proper typed
  obtain ⟨r,b⟩ := self (f := .var 0) (g := p :: context n) (.var rfl kp)
  exact ⟨[],_,r,trivial,wf n,.app (.lam kp b) typed⟩

/-- Once a value accepts any arrow, pass it its own first instance. -/
private theorem any_arrow (r : Ty) : SelfSpec.AcceptsSelf
    (.all .star (.all .star (.arr (.arr (.var 1) (.var 0)) r))) := by
  intro g f fn
  have right := F1.HasType.inst (.inst fn kb) kb
  cases F1.Boundary.typing_is_proper right with
  | arr ka kt =>
    have left := F1.HasType.inst (.inst fn ka) kt
    exact ⟨_,.app left right⟩

private theorem flat : SelfSpec.AcceptsSelf
    (.all .star (.arr (.arr (.var 0) bottom) bottom)) := by
  intro g f fn
  have right := F1.HasType.inst fn kb
  have left := F1.HasType.inst fn (.arr kb kb)
  exact ⟨bottom,.app left right⟩

private theorem active (dev : Develop a (.lam b)) (nf : redexes b = 0)
    (act : Active (.lam b)) (lim : Limits (.lam b) 0 b) :
    F1.Typable (.app Term.selfApp a) := by
  let n := freeWidth a
  by_cases rv : Returns (.lam b)
  · have kx : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
    have h := operator dev nf act lim kx (.var (i := 0) rfl) (fun _ => rv) (Nat.le_refl n)
    apply close _ (any_arrow (read (mark 0 (.arr (.var 1) (.var 0))) bottom b)) (n := n)
    apply F1.HasType.gen
    apply F1.HasType.gen
    rw [ctx,ctx]
    exact h
  · have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
    have ret : bottom ≠ bottom → Returns (.lam b) := fun no => (no rfl).elim
    have h := operator dev nf act lim kx kb ret (Nat.le_refl n)
    have ne : ∀ c, b ≠ .lam c := by rintro c rfl; exact rv trivial
    have no : b ≠ .var 0 := by rintro rfl; exact act rfl
    rw [(check act ret nf lim (.var 0)).2 ne no (fun yes => (rv yes).elim)] at h
    apply close _ flat (n := n)
    apply F1.HasType.gen
    rw [ctx]
    exact h

/-- In the passive case the two-round endpoint type already suffices. -/
theorem passive (first : Develop a u) (next : Develop u v) (nf : redexes v = 0)
    (quiet : ¬ Active v) : F1.Typable (.app Term.selfApp a) := by
  have h := PairExact.typing first next nf (Nat.le_refl (freeWidth a))
  apply close h
  intro g f fn
  cases v with
  | var | app =>
    exact ⟨bottom,.app (.inst fn (.arr kb kb)) fn⟩
  | lam b =>
    have no : ¬ UniformArrowOperand.calls 0 b = true := fun yes =>
      quiet ((BatchVisible.active_test (b := b) nf).mpr yes)
    rw [PairType.canonical,PairType.code,if_neg no] at fn
    exact ⟨_,.app (.inst fn (F1.Boundary.typing_is_proper fn)) fn⟩

/-- A successful schedule for Δ a gives one for the two copies of the
complete first image. -/
theorem copies (path : Path 3 (.app Term.selfApp a) w) (nw : redexes w = 0) :
    Path 2 (.app (step a) (step a)) w := by
  obtain ⟨_,d,p⟩ := path
  exact Sweep.strip p nw (Sweep.triangle d)

/-- The original operand need not be a lambda or normal. It can use
duplication inside an arbitrary single development to normal form. -/
theorem one (path : Path 3 (.app Term.selfApp a) w) (nw : redexes w = 0)
    (dev : Develop a v) (nf : redexes v = 0) :
    F1.Typable (.app Term.selfApp a) := by
  by_cases act : Active v
  · have two := copies path nw
    have eq : step a = v := Sweep.optimal (k := 1) ⟨_,dev,rfl⟩ nf
    rw [eq] at two
    cases v with
    | var | app => contradiction
    | lam b =>
      have use := SweepSafe.positive two nw (.beta (b := b) (v := .lam b))
      have fixed : step b = b := NestDepth.still (t := b) nf (Sweep.develops b)
      have ready : BatchSpec.Ready b (.lam b) := by
        obtain ⟨_,d,rest⟩ := two
        have tail := Sweep.strip rest nw (Sweep.triangle d)
        rw [Sweep.step,Sweep.step,fixed,if_pos use] at tail
        obtain ⟨_,last,rfl⟩ := tail
        exact ⟨nf,_,last,nw⟩
      exact active dev nf act (BatchShape.limits (b := b) nf ready)
  · exact passive dev (.refl _) nf act

end FrontierResearch.Lowering.LiveSelf
