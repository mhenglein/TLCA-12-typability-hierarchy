import FrontierResearch.Lowering.ProbeSingleStep
import FrontierResearch.Lowering.NormalHead

namespace FrontierResearch.Lowering.CriticalPositiveHead

open Problem5 Problem5.Omega Subject SubjectPreservation
open SingleRedex FixedOperator CriticalHead
open ProbeSingleStep
open NormalHead (Develop)

private theorem app_normal (h : redexes (.app f v) = 0) :
    redexes f = 0 ∧ redexes v = 0 ∧ ∀ b, f ≠ .lam b := by
  change _ + redexes f + redexes v = 0 at h
  refine ⟨by omega, by omega, ?_⟩
  rintro b rfl
  change 1 + redexes (.lam b) + redexes v = 0 at h
  omega

private theorem hit_develop (e : Hit b v m n) (positive : 0 < occurrences 0 b) :
    Develop m n := by
  induction e with
  | beta => exact .beta (Develop.refl _) (Develop.refl _) positive
  | lam e ih => exact .lam ih
  | left e ih => exact .app ih (Develop.refl _)
  | right e ih => exact .app (Develop.refl _) ih

private theorem used_normal (b : Term) (s : Nat → Term) (norm : redexes (subst s b) = 0)
    (positive : 0 < occurrences i b) : redexes (s i) = 0 := by
  induction b generalizing s i with
  | var j =>
    by_cases e : i = j
    · subst j; exact norm
    · simp [occurrences, e] at positive
  | lam b ih =>
    have low := ih (lift s) norm (i := i+1) positive
    simpa [lift, VariableSpine.redexes_rename] using low
  | app f v ihf ihv =>
    obtain ⟨nf,nv,_⟩ := app_normal norm
    change 0 < occurrences i f + occurrences i v at positive
    by_cases used : 0 < occurrences i f
    · exact ihf s nf used
    · exact ihv s nv (by omega)

private theorem normal_subst_reflect (m : Term) (s : Nat → Term)
    (normal : redexes (subst s m) = 0) : redexes m = 0 := by
  induction m generalizing s with
  | var => rfl
  | lam b ih =>
    apply ih (s := lift s)
    simpa [subst, redexes] using normal
  | app f u ihf ihu =>
    obtain ⟨hf, hu, ne⟩ := app_normal normal
    cases f with
    | var i =>
      have hf' := ihf (s := s) hf
      have hu' := ihu (s := s) hu
      change 0 + redexes (.var i) + redexes u = 0
      simp [hf', hu']
    | app f v =>
      have hf' := ihf (s := s) hf
      have hu' := ihu (s := s) hu
      change 0 + redexes (.app f v) + redexes u = 0
      simp [hf', hu']
    | lam b => exact (ne _ rfl).elim

private theorem hit_source_nonlam (e : Hit b v m n) (target : ∀ z, n ≠ .lam z) :
    ∀ z, m ≠ .lam z := by
  induction e with
  | beta => intro z eq; cases eq
  | lam e ih => intro z eq; exact target _ (by cases eq; rfl)
  | left e ih => intro z eq; cases eq
  | right e ih => intro z eq; cases eq

private theorem hit_normal_count (e : Hit b v m n) (positive : 0 < occurrences 0 b)
    (nf : redexes n = 0) :
    redexes m = 1 ∧ redexes b = 0 ∧ redexes v = 0 := by
  induction e with
  | beta =>
    have body : redexes b = 0 := normal_subst_reflect b (one v) (by simpa [inst] using nf)
    have arg : redexes v = 0 := used_normal b (one v) (by simpa [inst] using nf) positive
    refine ⟨?_, body, arg⟩
    change 1 + redexes b + redexes v = 1
    omega
  | lam e ih =>
    obtain ⟨count, hb, hv⟩ := ih nf
    simpa [redexes] using And.intro count (And.intro hb hv)
  | @left f g a e ih =>
    obtain ⟨fn, un, ne⟩ := app_normal nf
    obtain ⟨count, hb, hv⟩ := ih fn
    have notlam : ∀ z, f ≠ .lam z := hit_source_nonlam e ne
    cases f with
    | var i =>
      simp [redexes] at count
    | app f u =>
      refine ⟨?_, hb, hv⟩
      change 0 + redexes (.app f u) + redexes a = 1
      omega
    | lam z => exact (notlam z rfl).elim
  | @right a w f e ih =>
    obtain ⟨fn, wn, ne⟩ := app_normal nf
    obtain ⟨count, hb, hv⟩ := ih wn
    cases f with
    | var i =>
      refine ⟨?_, hb, hv⟩
      change 0 + redexes (.var i) + redexes a = 1
      omega
    | app f u =>
      refine ⟨?_, hb, hv⟩
      change 0 + redexes (.app f u) + redexes a = 1
      omega
    | lam z => exact (ne z rfl).elim

private theorem root_hit_normal (e : Hit c a (.app (.lam b) u) w)
    (nf : redexes w = 0) : c = b ∧ a = u ∧ w = inst b u := by
  cases e with
  | beta => exact ⟨rfl, rfl, rfl⟩
  | left e =>
    cases e with
    | lam e =>
      change 1 + redexes _ + redexes u = 0 at nf
      omega
  | right e =>
    change 1 + redexes b + redexes _ = 0 at nf
    omega

private theorem byLast {motive : List Term → Prop} (vs : List Term)
    (nil : motive []) (snoc : ∀ ws v, motive ws → motive (ws ++ [v])) : motive vs := by
  suffices ∀ ws : List Term, motive ws.reverse by simpa using this vs.reverse
  intro ws
  induction ws with
  | nil => exact nil
  | cons v ws ih => simpa only [List.reverse_cons] using snoc _ v ih

private theorem apps_app (m : Term) (head : ∃ f u, m = .app f u) (vs : List Term) :
    ∃ f u, Splice.apps m vs = .app f u := by
  induction vs generalizing m with
  | nil => exact head
  | cons v vs ih =>
    obtain ⟨f,u,rfl⟩ := head
    simpa [Splice.apps] using ih (m := .app (.app f u) v) ⟨_,_,rfl⟩

private theorem spine_redex_positive (b u : Term) (vs : List Term) :
    0 < redexes (Splice.apps (.app (.lam b) u) vs) := by
  induction vs using byLast with
  | nil =>
    change 0 < 1 + redexes b + redexes u
    omega
  | snoc vs z ih =>
    rw [show Splice.apps (.app (.lam b) u) (vs ++ [z]) =
      .app (Splice.apps (.app (.lam b) u) vs) z by
        simp [Splice.apps, List.foldl_append]]
    change 0 < _ + redexes (Splice.apps (.app (.lam b) u) vs) + redexes z
    omega

private def HeadCase (b u : Term) (vs : List Term) (n : Term) : Prop :=
  n = Splice.apps (inst b u) vs ∧ 0 < occurrences 0 b ∧ redexes n = 1

private theorem separate_zero_dev
    (e : Hit f v (.app (.lam b) u) n) (pos : 0 < occurrences 0 f)
    (t : Hit c a n w) (use : 0 < occurrences 0 c) (nf : redexes w = 0) :
    Develop (.app (.lam b) u) w ∨ HeadCase b u [] n := by
  cases e with
  | beta =>
    have count := (hit_normal_count t use nf).1
    exact .inr ⟨rfl, pos, count⟩
  | left e =>
    cases e with
    | lam e =>
      obtain ⟨rfl, rfl, rfl⟩ := root_hit_normal t nf
      exact .inl (.beta (hit_develop e pos) (Develop.refl _) use)
  | right e =>
    obtain ⟨rfl, rfl, rfl⟩ := root_hit_normal t nf
    exact .inl (.beta (Develop.refl _) (hit_develop e pos) use)

private theorem head_hit_lambda_aux
    (e : Hit c a (Splice.apps (.app (.lam b) u) vs) n) (eqd : n = .lam d) :
    vs = [] ∧ c = b ∧ a = u ∧ inst b u = .lam d := by
  induction vs using byLast generalizing c a n d with
  | nil =>
    cases e with
    | beta => exact ⟨rfl, rfl, rfl, eqd⟩
    | left e => cases eqd
    | right e => cases eqd
  | snoc vs z ih =>
    have eq : Splice.apps (.app (.lam b) u) (vs ++ [z]) =
        .app (Splice.apps (.app (.lam b) u) vs) z := by
      simp [Splice.apps, List.foldl_append]
    rw [eq] at e
    generalize hq : Splice.apps (.app (.lam b) u) vs = q' at e
    have appq : ∃ f u, q' = .app f u := by
      obtain ⟨f,u,hu⟩ := apps_app (.app (.lam b) u) ⟨_,_,rfl⟩ vs
      exact ⟨f,u, by rw [← hq]; exact hu⟩
    cases q' with
    | var i =>
      obtain ⟨f,u,eqapp⟩ := appq
      exact (by cases eqapp)
    | lam body =>
      obtain ⟨f,u,eqapp⟩ := appq
      exact (by cases eqapp)
    | app f z0 => cases e <;> cases eqd

private theorem pair_dev
    (e : Hit f v (Splice.apps (.app (.lam b) u) vs) n) (pos : 0 < occurrences 0 f)
    (t : Hit c a n w) (use : 0 < occurrences 0 c) (nf : redexes w = 0) :
    Develop (Splice.apps (.app (.lam b) u) vs) w ∨ HeadCase b u vs n := by
  induction vs using byLast generalizing f v n c a w with
  | nil => exact separate_zero_dev e pos t use nf
  | snoc vs z ih =>
    have eq : Splice.apps (.app (.lam b) u) (vs ++ [z]) =
        .app (Splice.apps (.app (.lam b) u) vs) z := by
      simp [Splice.apps, List.foldl_append]
    rw [eq] at e
    generalize hq : Splice.apps (.app (.lam b) u) vs = q' at e
    have appq : ∃ p q, q' = .app p q := by
      obtain ⟨p,q,hp⟩ := apps_app (.app (.lam b) u) ⟨_,_,rfl⟩ vs
      exact ⟨p,q, by rw [← hq]; exact hp⟩
    cases q' with
    | var i =>
      obtain ⟨p,q,eqapp⟩ := appq
      exact (by cases eqapp)
    | lam body =>
      obtain ⟨p,q,eqapp⟩ := appq
      exact (by cases eqapp)
    | app p q =>
      have sourceEq : Splice.apps (.app (.lam b) u) (vs ++ [z]) =
          .app (.app p q) z := by rw [eq, hq]
      cases e with
      | right earg =>
        cases t with
        | left tfn =>
          have dfn := hit_develop tfn use
          have darg := hit_develop earg pos
          rw [sourceEq]
          exact Or.inl (Develop.app dfn darg)
        | right targ =>
          have : False := by
            have fn := (app_normal nf).1
            have posq : 0 < redexes (.app p q) := by
              rw [← hq]
              exact spine_redex_positive b u vs
            omega
          exact this.elim
      | left ehead =>
        cases t with
        | right targ =>
          have dhead := hit_develop ehead pos
          have dtarg := hit_develop targ use
          rw [sourceEq]
          exact Or.inl (Develop.app dhead dtarg)
        | left tfn =>
          obtain ⟨nfhead, nfz, _⟩ := app_normal nf
          rw [← hq] at ehead
          obtain hdev | hcase := ih ehead pos tfn use nfhead
          · apply Or.inl
            rw [sourceEq]
            rw [hq] at hdev
            exact Develop.app hdev (Develop.refl z)
          · obtain ⟨head, occ, _⟩ := hcase
            have count := hit_normal_count (.left tfn) use nf |>.1
            refine Or.inr ⟨?_, occ, count⟩
            simp [head, Splice.apps, List.foldl_append]
        | beta =>
          rw [← hq] at ehead
          obtain ⟨vsz, rfl, rfl, headEq⟩ := head_hit_lambda_aux ehead rfl
          cases vsz
          exact Or.inr ⟨by
            exact congrArg (fun x : Term => Term.app x z) headEq.symm, pos, by
            exact hit_normal_count (.beta : Hit _ _ _ _) use nf |>.1⟩

/-- Either one positive development supplies the typing or the first
step exposes the exact head contractum with just one redex left. -/
theorem separate
    (s : Hit f v (Splice.apps (.app (.lam b) u) vs) n)
    (pos : 0 < occurrences 0 f)
    (t : Hit c a n w) (use : 0 < occurrences 0 c) (nf : redexes w = 0) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) ∨
      (n = Splice.apps (inst b u) vs ∧
        0 < occurrences 0 b ∧ redexes n = 1) := by
  obtain hdev | hcase := pair_dev s pos t use nf
  · exact Or.inl (NormalHead.develop_to_normal_typable hdev nf)
  · exact Or.inr hcase

end FrontierResearch.Lowering.CriticalPositiveHead
