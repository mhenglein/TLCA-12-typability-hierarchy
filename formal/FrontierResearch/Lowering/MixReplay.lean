import FrontierResearch.Lowering.MixChoice

/-! Replay the particular one-call development with I. The protected
variable y has type Y and is never itself a function in the original
body. A chain x y can still become a function after substituting I.
Give this call type bottom using the second projection. -/
namespace FrontierResearch.Lowering.MixReplay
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

open MixChoice

private def Env (g : List Ty) (x : Nat) (s : Nat → Term) (m : Term) :=
  s x = Term.identity ∧ (∀ i, i ≠ x → Neutral (s i)) ∧
    ∀ i, i < freeWidth m →
      if i = x then F1.HasType kinds g (.var i) choice else
        F1.HasType kinds g (.var i) bottom ∨ (F1.HasType kinds g (.var i) Y ∧ calls i m = false)

private def Typed (g : List Ty) (m w : Term) :=
  (∃ t, F1.HasType kinds g m t) ∧
  (Neutral w → F1.HasType kinds g m bottom ∨ (∃ i, m = .var i ∧ F1.HasType kinds g m Y)) ∧
  (∀ f a, m = .app f a → ∃ t, F1.HasType kinds g m (.app G t))

private theorem app_cases (dev : Develop (.app f a) w) :
    (∃ l r, w = .app l r ∧ Develop f l ∧ Develop a r) ∨
    ∃ b c t, f = .lam b ∧ Develop b c ∧ Develop a t ∧ w = inst c t := by
  cases dev with
  | app l r => exact .inl ⟨_,_,rfl,l,r⟩
  | beta l r _ => exact .inr ⟨_,_,_,rfl,l,r,rfl⟩

private theorem body (m : Term) (nf : redexes m = 0)
    (env : Env g x s m) (dev : Develop (subst s m) w) (nw : redexes w = 0) :
    Typed g m w := by
  induction m generalizing x s g w with
  | var i =>
    have slot := env.2.2 i (Nat.lt_succ_self i)
    split at slot
    · rename_i eq
      subst i
      change Develop (s x) w at dev
      rw [env.1] at dev
      cases dev with
      | lam h => exact ⟨⟨_,slot⟩,fun ne => (ne _ rfl).elim,by simp⟩
    · rcases slot with h|⟨h,_⟩
      · exact ⟨⟨_,h⟩,fun _ => .inl h,by simp⟩
      · exact ⟨⟨_,h⟩,fun _ => .inr ⟨i,rfl,h⟩,by simp⟩
  | lam b ih =>
    have sub : Env (bottom :: g) (x+1) (lift s) b := by
      refine ⟨by simp [lift,env.1,Term.identity,rename,upRen],?_,?_⟩
      · rintro (_|i) ne c eq
        · contradiction
        · have safe := env.2.1 i (by omega)
          change rename Nat.succ (s i) = .lam c at eq
          generalize h : s i = z at safe eq
          cases z with
          | var | app => contradiction
          | lam => exact safe _ rfl
      · rintro (_|i) lt
        · exact .inl (.var rfl kb)
        · have slot := env.2.2 i (by simp only [freeWidth]; omega)
          by_cases e : i = x
          · rw [if_pos e] at slot
            rw [if_pos (congrArg Nat.succ e)]
            exact typing_weaken_head slot _
          · rw [if_neg e] at slot
            rw [if_neg (by omega)]
            rcases slot with h|⟨h,no⟩
            · exact .inl (typing_weaken_head h _)
            · exact .inr ⟨typing_weaken_head h _,no⟩
    cases dev with
    | lam d =>
      obtain ⟨⟨_,h⟩,_⟩ := ih nf sub d nw
      exact ⟨⟨_,.lam kb h⟩,fun ne => (ne _ rfl).elim,by simp⟩
  | app f a left right =>
    obtain ⟨ne,fn,an⟩ := NestDepth.app_nf nf
    have split : ∀ i, calls i (.app f a) = false →
        (f ≠ .var i ∧ calls i f = false) ∧ calls i a = false := by simp [calls]
    have ef : Env g x s f := by
      refine ⟨env.1,env.2.1,?_⟩
      intro i lt
      have slot := env.2.2 i (Nat.lt_of_lt_of_le lt (Nat.le_max_left ..))
      split at slot <;> rename_i eq
      · rw [if_pos eq]; exact slot
      · rw [if_neg eq]
        exact slot.imp_right (fun h => ⟨h.1,(split i h.2).1.2⟩)
    have ea : Env g x s a := by
      refine ⟨env.1,env.2.1,?_⟩
      intro i lt
      have slot := env.2.2 i (Nat.lt_of_lt_of_le lt (Nat.le_max_right ..))
      split at slot <;> rename_i eq
      · rw [if_pos eq]; exact slot
      · rw [if_neg eq]
        exact slot.imp_right (fun h => ⟨h.1,(split i h.2).2⟩)
    change Develop (.app (subst s f) (subst s a)) w at dev
    by_cases eq : f = .var x
    · subst f
      have op := ef.2.2 x (Nat.lt_succ_self x)
      rw [if_pos rfl] at op
      change Develop (.app (s x) (subst s a)) w at dev
      rw [env.1] at dev
      cases dev with
      | app l _ =>
        cases l
        exact ((NestDepth.app_nf nw).1 _ rfl).elim
      | beta l r _ =>
        cases l
        obtain ⟨⟨t,arg⟩,force,_⟩ := right an ea r nw
        have out := transform op arg
        refine ⟨⟨_,out⟩,?_,fun _ _ _ => ⟨_,out⟩⟩
        intro neu
        rcases force neu with h|⟨i,rfl,h⟩
        · exact .inl (preserve op h)
        · exact .inl (protected_arg op h)
    · have neu : Neutral (subst s f) := by
        cases f with
        | var i => exact env.2.1 i (by rintro rfl; exact eq rfl)
        | lam => exact (ne _ rfl).elim
        | app => intro c h; contradiction
      rcases app_cases dev with ⟨l,r,rfl,dl,dr⟩|⟨_,_,_,e,_⟩
      case inr => exact (neu _ e).elim
      obtain ⟨nl,fl,ar⟩ := NestDepth.app_nf nw
      obtain ⟨⟨_,arg⟩,_⟩ := right an ea dr ar
      have op : F1.HasType kinds g f bottom := by
        rcases (left fn ef dl fl).2.1 nl with h|⟨i,rfl,_⟩
        · exact h
        · have slot := env.2.2 i (Nat.lt_of_le_of_lt (Nat.le_refl i)
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left ..)))
          rw [if_neg (by rintro rfl; exact eq rfl)] at slot
          exact slot.resolve_right (fun h => (split i h.2).1.1 rfl)
      have out := F1.HasType.app (.inst op (.arr (F1.Boundary.typing_is_proper arg) kb)) arg
      exact ⟨⟨_,out⟩,fun _ => .inl out,fun _ _ _ => ⟨bottom,.inst out (.app (.var rfl) kb)⟩⟩

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

theorem direct (nf : redexes b = 0) (once : Once 0 b) (ready : Ready b Term.identity)
    (sz : freeWidth b ≤ n+1) :
    ∃ t, F1.HasType [] (context n) (.lam b) (scheme (.app G t)) := by
  have env : Env (choice :: context n) 0 (one Term.identity) b := by
    refine ⟨rfl,?_,?_⟩
    · rintro (_|i) h
      · exact (h rfl).elim
      · intro c eq; contradiction
    · rintro (_|j) lt
      · exact .var rfl kind
      · exact .inl (.var (by simp [context,show j < n by omega]) kb)
  obtain ⟨_,w,dev,nw⟩ := ready
  obtain ⟨a,e⟩ := once
  obtain ⟨t,h⟩ := (body b nf env dev nw).2.2 _ _ e
  refine ⟨t,.gen (.gen (.lam kind ?_))⟩
  rw [ctx,ctx]
  exact h

theorem delayed (nf : redexes (.lam c) = 0) (act : Active (.lam (.lam c)))
    (ready : Ready (.lam c) Term.identity) (pass : calls 0 c = false)
    (ne : Neutral c) (sz : freeWidth c ≤ n+2) :
    ∃ t, F1.HasType [] (context n) (.lam (.lam c)) (scheme (.arr Y (.app G t))) := by
  have env : Env (Y :: choice :: context n) 1 (lift (one Term.identity)) c := by
    refine ⟨rfl,?_,?_⟩
    · rintro (_|_|i) h
      · intro z eq; contradiction
      · exact (h rfl).elim
      · intro z eq; contradiction
    · rintro (_|_|i) lt
      · exact .inr ⟨.var rfl (.var rfl),pass⟩
      · exact .var rfl kind
      · exact .inl (.var (by simp [context,show i < n by omega]) kb)
  obtain ⟨_,w,step,nw⟩ := ready
  cases step with
  | lam dev =>
    have out : ∃ t, F1.HasType kinds (Y :: choice :: context n) c (.app G t) := by
      have typed := body c nf env dev nw
      cases c with
      | lam d => exact (ne d rfl).elim
      | app f a => exact typed.2.2 _ _ rfl
      | var i =>
        match i with
        | 0 | 1 => exact (act rfl).elim
        | j+2 =>
          have lt : j < n := by simp only [freeWidth] at sz; omega
          have h : F1.HasType kinds (Y :: choice :: context n) (.var (j+2)) bottom :=
            .var (by simp [context,lt]) kb
          exact ⟨bottom,.inst h (.app (.var rfl) kb)⟩
    obtain ⟨t,h⟩ := out
    refine ⟨t,.gen (.gen (.lam kind (.lam (.var rfl) ?_)))⟩
    rw [ctx,ctx]
    exact h

end FrontierResearch.Lowering.MixReplay
