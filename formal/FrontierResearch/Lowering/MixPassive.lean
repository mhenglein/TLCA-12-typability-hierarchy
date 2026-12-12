import FrontierResearch.Lowering.MixLambda

/-!
When all one-call images are passive, use x : ∀A.A → F A.
The single-call choice of F can be arbitrary. Repeated inputs need
only two choices. At constant ⊥ the outermost call suffices. At
identity use the test itself to see that the chain ends at ⊥.
-/
namespace FrontierResearch.Lowering.MixPassive
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec (Pair Iterates iterate endomorphism)
open NestPath (Ends)
open NestDepth (Neutral Uniform)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

open NestIdentity (ident poly)
open MixLambda (Solved)

private abbrev J := Ty.abs .star (.var 0)
private abbrev K := Ty.abs .star bottom
private abbrev op (r : Ty) := Ty.all unary (.arr flexible r)
private theorem kf : F1.HasKind [unary] flexible .star :=
  .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))

private def Outcome (b : Term) (t : Ty) :=
  ∀ {w}, Develop (inst b Term.identity) w → redexes w = 0 → Neutral w →
    F1.Conv [] .star (instantiate t J) bottom

/-- Induct only through the leading calls x a. A terminal lambda or
bare x cannot become neutral when x is the identity. -/
private theorem peel (ret : Returns v) (b : Term) (nf : redexes b = 0)
    (width : freeWidth b ≤ n+1) (lim : Limits v 0 b) :
    ∃ t, F1.HasType [unary] (flexible :: context n) b t ∧ Outcome b t ∧
      (Once 0 b → ∃ q, t = .app (.var 0) q) := by
  induction b with
  | lam a =>
    obtain ⟨t,h,_⟩ := BatchBody.flexible_term ret nf width lim
    refine ⟨_,h,?_,?_⟩
    · intro w step _ ne
      cases step; exact (ne _ rfl).elim
    · rintro ⟨_,e⟩; contradiction
  | var i =>
    obtain ⟨t,h,out⟩ := BatchBody.flexible_term ret nf width lim
    refine ⟨_,h,?_,?_⟩
    · intro w step _ ne
      cases i with
      | zero =>
        change Develop Term.identity w at step
        cases step; exact (ne _ rfl).elim
      | succ =>
        rw [out.1 ⟨by simp,by simp,by simp [Once]⟩]
        exact .refl kb
    · rintro ⟨_,e⟩; contradiction
  | app f a _ ih =>
    by_cases same : f = .var 0
    · subst f
      have argSize : freeWidth a ≤ n+1 := Nat.le_trans (Nat.le_max_right ..) width
      obtain ⟨t,arg,tail,_⟩ := ih (NestDepth.app_nf nf).2.2 argSize lim.2.1
      have fn : F1.HasType [unary] (flexible :: context n) (.var 0) flexible := .var rfl kf
      refine ⟨.app (.var 0) t,.app (.inst fn (F1.Boundary.typing_is_proper arg)) arg,
        ?_,fun _ => ⟨t,rfl⟩⟩
      intro w step nw ne
      change Develop (.app Term.identity (inst a Term.identity)) w at step
      cases step with
      | app l _ =>
        cases l
        exact ((NestDepth.app_nf nw).1 _ rfl).elim
      | beta l r _ =>
        cases l
        have conv := tail r nw ne
        have kt := (F1.conv_wellKinded conv).1
        exact .trans (.beta (.var rfl) kt kt) conv
    · have stop : ¬ Once 0 (.app f a) := by rintro ⟨_,e⟩; exact same (Term.app.inj e).1
      obtain ⟨t,h,out⟩ := BatchBody.flexible_term ret nf width lim
      refine ⟨_,h,?_,fun hit => (stop hit).elim⟩
      intro _ _ _ _
      rw [out.1 ⟨by simp,by simp,stop⟩]
      exact .refl kb

private theorem repeat_at (val : F1.HasType [] (context n) m q)
    (k : F1.HasKind [] F unary) (arg : F1.Conv [] .star q (instantiate flexible F))
    (cv : F1.Conv [] .star (instantiate t F) bottom) : Iterates n (op t) m := by
  intro f fn j
  have head := F1.HasType.inst fn k
  refine iterate (fun z => F1.HasType [] (op t :: context n) z q)
    (typing_weaken_head val _) ?_ j
  intro z hz
  have out := F1.HasType.app head (.conv hz arg (F1.conv_wellKinded arg).2)
  have neutral := F1.HasType.conv out cv kb
  exact ⟨.inst neutral (F1.Boundary.typing_is_proper val),_,out⟩

theorem direct (nf : redexes b = 0) (hit : Active (.lam b)) (once : Once 0 b)
    (ret : Returns w) (one : Limits w 0 b)
    (pass : ∀ v, Ready b v → ¬ Active v) : Solved b := by
  let n := freeWidth (.lam b)
  have width : freeWidth b ≤ n+1 := by simp only [n,freeWidth]; omega
  obtain ⟨t,typed,tail,shape⟩ := peel ret b nf width one
  obtain ⟨q,rfl⟩ := shape once
  have h : F1.HasType [] (context n) (.lam b) (op (.app (.var 0) q)) := by
    have eq : (context n).map (Ty.rename Nat.succ) = context n := by
      simp [context,bottom,Ty.rename,upRen]
    exact .gen (.lam kf (by rw [eq]; exact typed))
  refine ⟨_,h,?_,?_⟩
  · intro v j m hv off
    obtain ⟨_,arg⟩ := off.family (pass v hv)
    exact BatchInput.from_flexible arg
  · intro v u j m pair ne off
    have neutral : Neutral u := ne (by obtain ⟨a,rfl⟩ := once; intro c eq; contradiction)
    have nr := NestNeutral.no_return hit once pair neutral
    have pa := pass _ pair.first
    have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
    intro f fn
    by_cases id : v = Term.identity
    · subst v
      refine repeat_at (t := .app (.var 0) q) (NestIdentity.offer_id off nr pa)
        (show F1.HasKind [] J unary from .abs (.var rfl)) ?_ (tail pair.inner pair.outer.1 neutral) fn
      exact .all (.arr (.refl ka) (.sym (.beta (.var rfl) ka ka)))
    · have kq : F1.HasKind [unary] q .star := by
        cases F1.Boundary.typing_is_proper typed with
        | app _ k => exact k
      have kt : F1.HasKind [] (instantiate q K) .star := by
        unfold instantiate
        apply F1.Boundary.kind_subst kq
        rintro (_|i) k hk _
        · cases hk; exact .abs kb
        · simp at hk
      refine repeat_at (t := .app (.var 0) q) (NestIdentity.offer_poly off nr pa id)
        (show F1.HasKind [] K unary from .abs kb) ?_ (.beta kb kt kb) fn
      exact .all (.arr (.refl ka) (.sym (.beta kb ka kb)))

end FrontierResearch.Lowering.MixPassive
