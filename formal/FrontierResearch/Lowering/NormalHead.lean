import FrontierResearch.Lowering.CriticalDemands
import FrontierResearch.Lowering.OneUnusedSplice

/-! When the entire head contractum is beta normal, copies of a lambda only
need one type. A neutral copy can take the bottom type and then any result. -/
namespace FrontierResearch.Lowering.NormalHead

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands SubjectPreservation

private abbrev bot := FreeHeadLowering.bottom
private theorem kb : F1.HasKind [] bot .star := .all (.var rfl)

/-- Give each leading lambda a bottom domain and the final neutral term
the bottom type. This type is closed and independent of variable names. -/
def normalType : Term → Ty
  | .lam b => .arr bot (normalType b)
  | .var _ | .app _ _ => bot

private theorem proper (m : Term) : F1.HasKind [] (normalType m) .star := by
  induction m with
  | var | app => exact kb
  | lam b ih => exact .arr kb ih

private theorem type_rename (m : Term) (r : Nat → Nat) : normalType (rename r m) = normalType m := by
  induction m generalizing r with
  | var | app => rfl
  | lam b ih => simp [normalType,rename,ih]

private def Fits (r : Term) (a : Ty) : Prop := ∀ b, r = .lam b → a = normalType r
private abbrev Can (g : List Ty) (m r : Term) : Prop :=
  ∀ t, F1.HasKind [] t .star → Fits r t → F1.HasType [] g m t

private theorem own_type (r : Term) : Fits r (normalType r) := fun _ _ => rfl

private theorem fits_rename (r : Nat → Nat) (m : Term) (t : Ty) : Fits (rename r m) t ↔ Fits m t := by
  cases m <;> simp [Fits,rename,normalType,type_rename]

private theorem app_normal (h : redexes (.app f v) = 0) :
    redexes f = 0 ∧ redexes v = 0 ∧ ∀ b, f ≠ .lam b := by
  change _ + redexes f + redexes v = 0 at h
  refine ⟨by omega,by omega,?_⟩
  rintro b rfl
  change 1 + redexes (.lam b) + redexes v = 0 at h
  omega

private theorem combine (fn : Can g f fr) (arg : F1.HasType [] g v a) (ne : ∀ b, fr ≠ .lam b) :
    Can g (.app f v) (.app fr vr) := by
  intro t kt _
  exact .app (fn (.arr a t) (.arr (F1.Boundary.typing_is_proper arg) kt) (fun b eq => (ne b eq).elim)) arg

private theorem used_index (m : Term) (use : 0 < occurrences i m) : i < freeWidth m := by
  by_cases far : freeWidth m ≤ i
  · exact ((Nat.ne_of_gt use) (OneUnusedSplice.no_far_use m i far)).elim
  · omega

private theorem used_normal (b : Term) (s : Nat → Term) (norm : redexes (subst s b) = 0)
    (positive : 0 < occurrences i b) : redexes (s i) = 0 := by
  induction b generalizing s i with
  | var j =>
    by_cases e : i = j
    · subst j; exact norm
    · simp [occurrences,e] at positive
  | lam b ih =>
    have low := ih (lift s) norm (i := i+1) positive
    simpa [lift,VariableSpine.redexes_rename] using low
  | app f v ihf ihv =>
    obtain ⟨nf,nv,_⟩ := app_normal norm
    change 0 < occurrences i f + occurrences i v at positive
    by_cases used : 0 < occurrences i f
    · exact ihf s nf used
    · exact ihv s nv (by omega)

private theorem declared (u : Term) : Can (normalType u :: g) (.var 0) u := by
  intro t kt fits
  cases u with
  | var | app => exact .inst (.var (a := bot) rfl kb) kt
  | lam b =>
    rw [fits b rfl]
    exact .var rfl (proper _)

/-- Parallel beta development. A contracted binder must occur in its developed body. -/
inductive Develop : Term → Term → Prop where
  | var (i : Nat) : Develop (.var i) (.var i)
  | lam : Develop b B → Develop (.lam b) (.lam B)
  | app : Develop f F → Develop u U → Develop (.app f u) (.app F U)
  | beta : Develop b B → Develop u U → 0 < occurrences 0 B →
      Develop (.app (.lam b) u) (inst B U)

theorem Develop.refl (m : Term) : Develop m m := by
  induction m with
  | var i => exact .var i
  | lam b ih => exact .lam ih
  | app f u ihf ihu => exact .app ihf ihu

/-- A parallel development expands into ordinary beta steps. -/
theorem Develop.steps (h : Develop m n) : Steps m n := by
  induction h with
  | var _ => exact .refl _
  | lam _ ih => exact ih.under_lam
  | app _ _ ihf ihu => exact ihf.under_app ihu
  | beta _ _ _ ihb ihu => exact (ihb.under_lam.under_app ihu).trans (.cons (.beta _ _) (.refl _))

private def consSub (a : Term) (s : Nat → Term) : Nat → Term
  | 0 => a
  | i+1 => s i

private theorem subst_inst_comp (b u : Term) (s : Nat → Term) :
    subst s (inst b u) = subst (consSub (subst s u) s) b := by
  simp only [inst, TermCandidates.subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rfl

private theorem from_develop (dev : Develop b B) (normal : redexes (subst s B) = 0)
    (lookup : ∀ i, 0 < occurrences i b → Can g (.var i) (s i)) :
    Can g b (subst s B) := by
  induction dev generalizing s g with
  | var i => exact lookup i (by simp [occurrences])
  | @lam b B h ih =>
    intro t _ fit
    have eq := fit (subst (lift s) B) rfl
    rw [eq]
    change F1.HasType [] g (.lam b) (.arr bot (normalType (subst (lift s) B)))
    apply F1.HasType.lam kb
    have normalBody : redexes (subst (lift s) B) = 0 := by
      simpa [subst, redexes] using normal
    apply (ih (s := lift s) (g := bot :: g) normalBody)
    · intro i use
      cases i with
      | zero => exact fun t kt _ => .inst (.var (a := bot) rfl kb) kt
      | succ i =>
        intro t kt ft
        have outerUse : 0 < occurrences i (.lam b) := by
          simpa [occurrences] using use
        exact typing_weaken_head
          (lookup i outerUse t kt ((fits_rename Nat.succ (s i) t).mp ft)) bot
    · exact proper _
    · exact own_type _
  | @app f F u U hf hu ihf ihu =>
    obtain ⟨nf,nu,ne⟩ := app_normal normal
    have left := ihf (s := s) (g := g) nf (fun i use =>
      lookup i (by simp only [occurrences]; omega))
    have right := ihu (s := s) (g := g) nu (fun i use =>
      lookup i (by simp only [occurrences]; omega))
    exact combine left (right _ (proper _) (own_type _)) ne
  | @beta b B u U hb hu positive ihb ihu =>
    have comp := subst_inst_comp B U s
    have normalBody : redexes (subst (consSub (subst s U) s) B) = 0 := by
      rw [← comp]
      exact normal
    have normalArg : redexes (subst s U) = 0 := by
      have h := used_normal B (consSub (subst s U) s) (i := 0) normalBody positive
      simpa [consSub] using h
    have argCan := ihu (s := s) (g := g) normalArg (fun i use =>
      lookup i (by simp only [occurrences]; omega))
    have arg : F1.HasType [] g u (normalType (subst s U)) :=
      argCan _ (proper _) (own_type _)
    have bodyCan := ihb (s := consSub (subst s U) s)
      (g := normalType (subst s U) :: g) normalBody (by
        intro i use
        cases i with
        | zero => exact declared (subst s U)
        | succ i =>
          intro t kt ft
          have outerUse : 0 < occurrences i (.app (.lam b) u) := by
            simp only [occurrences]
            omega
          exact typing_weaken_head (lookup i outerUse t kt ft)
            (normalType (subst s U)))
    intro t kt fit
    have fitBody : Fits (subst (consSub (subst s U) s) B) t := by
      rw [← comp]
      exact fit
    exact .app (.lam (proper _) (bodyCan t kt fitBody)) arg

private theorem from_vars (b : Term) (s : Nat → Term) (normal : redexes (subst s b) = 0)
    (lookup : ∀ i, 0 < occurrences i b → Can g (.var i) (s i)) : Can g b (subst s b) :=
  from_develop (Develop.refl b) normal lookup

private theorem normal_in_context (m : Term) (normal : redexes m = 0) (fit : freeWidth m ≤ n) :
    Can (context n) m m := by
  have eq : subst Term.var m = m := (VariableSpine.subst_vars m id).trans (rename_id m)
  have h := from_vars m Term.var (by rwa [eq]) (g := context n) (by
    intro i use t kt _
    have hi := Nat.lt_of_lt_of_le (used_index m use) fit
    exact .inst (.var (a := bot) (by simp [context,hi]) kb) kt)
  rwa [eq] at h

private theorem through_spine (vs : List Term)
    (root : redexes raw = 0 → freeWidth raw ≤ n → Can (context n) f raw)
    (norm : redexes (Splice.apps raw vs) = 0) (fit : freeWidth (Splice.apps raw vs) ≤ n) :
    Can (context n) (Splice.apps f vs) (Splice.apps raw vs) := by
  induction vs generalizing f raw with
  | nil => exact root norm fit
  | cons v vs ih =>
    apply ih (f := .app f v) (raw := .app raw v) _ norm fit
    intro h width
    have parts := Nat.max_le.mp width
    obtain ⟨nf,nv,ne⟩ := app_normal h
    exact combine (root nf parts.1) (normal_in_context v nv parts.2 _ (proper _) (own_type _)) ne

/-- At any positive use count, full normality of the head contractum types
the unreduced program. The type is computed from the leading lambdas of that
contractum. No typing of the source or operand is assumed. -/
theorem positive (use : 0 < occurrences 0 b) (norm : redexes (Splice.apps (inst b u) vs) = 0)
    (bodyFit : freeWidth b ≤ n+1) (argFit : freeWidth u ≤ n) (fit : freeWidth (Splice.apps (inst b u) vs) ≤ n) :
    F1.HasType [] (context n) (Splice.apps (.app (.lam b) u) vs) (normalType (Splice.apps (inst b u) vs)) := by
  apply through_spine vs (raw := inst b u) _ norm fit _ (proper _) (own_type _)
  intro normal _
  have nu : redexes u = 0 := used_normal b (one u) normal use
  have arg := normal_in_context u nu argFit _ (proper _) (own_type _)
  have body := from_vars b (one u) normal (g := normalType u :: context n) (by
    intro i used
    cases i with
    | zero => exact declared u
    | succ i =>
      have bound := used_index b used
      have hi : i < n := by omega
      exact fun t kt _ => .inst (.var (a := bot) (by simp [context,hi]) kb) kt)
  exact fun t kt okay => .app (.lam (proper _) (body t kt okay)) arg

private theorem operand_typable (good : F1.Typable (Splice.apps (.app (.lam b) u) vs)) : F1.Typable u := by
  have head {f : Term} (vs : List Term) (ht : F1.Typable (Splice.apps f vs)) : F1.Typable f := by
    induction vs generalizing f with
    | nil => exact ht
    | cons v vs ih => exact FixedResultReduction.function_typable (ih ht)
  exact FixedResultReduction.argument_typable (head vs good)

/-- With a normal head contractum the only remaining obligation is the
operand itself. This includes an erased, open or nonnormal operand. -/
theorem typable_iff (norm : redexes (Splice.apps (inst b u) vs) = 0) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) ↔ F1.Typable u := by
  refine ⟨operand_typable,?_⟩
  intro arg
  by_cases erased : occurrences 0 b = 0
  · exact CriticalHead.head_erasure erased arg (normal_typable norm)
  · let n := freeWidth b + freeWidth u + freeWidth (Splice.apps (inst b u) vs)
    have ht := positive (n := n) (by omega) norm (by dsimp [n]; omega)
      (by dsimp [n]; omega) (by dsimp [n]; omega)
    refine ⟨[],context n,_,trivial,?_,ht⟩
    intro z hz
    exact (List.mem_replicate.mp hz).2 ▸ kb

/-- Contracting a critical head always leaves another beta redex. -/
theorem critical_contractum (h : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs)) :
    0 < redexes (Splice.apps (inst b u) vs) := by
  by_cases normal : redexes (Splice.apps (inst b u) vs) = 0
  · exact (h.fails ((typable_iff normal).mpr h.operand)).elim
  · omega

theorem develop_to_normal_typable (dev : Develop m n) (normal : redexes n = 0) :
    F1.Typable m := by
  have eq : subst Term.var n = n :=
    (VariableSpine.subst_vars n id).trans (rename_id n)
  let width := freeWidth m
  have can := from_develop (g := context width) (s := Term.var) dev (by
    rwa [eq]) (by
    intro i use t kt _
    have hi : i < width := Nat.lt_of_lt_of_le (used_index m use) (Nat.le_refl _)
    exact .inst (.var (a := bot) (by simp [context, width, hi]) kb) kt)
  have can' : Can (context width) m n := by simpa [eq] using can
  refine ⟨[], context width, normalType n, trivial, ?_, can' _ (proper _) (own_type _)⟩
  intro t ht
  exact (List.mem_replicate.mp ht).2 ▸ kb

/-- A deterministic one-round complete-development checker.  It recursively
  develops every original child redex.  At a source beta head it records the
  developed body and argument, and rejects exactly when the developed body
  erases its binder.  The result carries the `Develop` certificate. -/
def completeDevelopment : (m : Term) → Option { n : Term // Develop m n }
  | .var i => some ⟨.var i, .var i⟩
  | .lam b =>
    match completeDevelopment b with
    | none => none
    | some B => some ⟨.lam B.1, .lam B.2⟩
  | .app (.lam b) u =>
    match completeDevelopment b, completeDevelopment u with
    | some B, some U =>
      if h : 0 < occurrences 0 B.1 then
        some ⟨inst B.1 U.1, .beta B.2 U.2 h⟩
      else none
    | _, _ => none
  | .app f u =>
    match completeDevelopment f, completeDevelopment u with
    | some F, some U => some ⟨.app F.1 U.1, .app F.2 U.2⟩
    | _, _ => none

def normalDevelopment (m : Term) : Option Term :=
  match completeDevelopment m with
  | some n => if redexes n.1 = 0 then some n.1 else none
  | none => none

theorem normalDevelopment_sound {m n : Term}
    (h : normalDevelopment m = some n) :
    Develop m n ∧ redexes n = 0 := by
  unfold normalDevelopment at h
  cases hc : completeDevelopment m with
  | none => simp [hc] at h
  | some c =>
    by_cases normal : redexes c.1 = 0
    · simp [hc, normal] at h
      cases h
      exact ⟨c.2, normal⟩
    · simp [hc, normal] at h

theorem normalDevelopment_typable {m n : Term}
    (h : normalDevelopment m = some n) : F1.Typable m := by
  obtain ⟨cert, normal⟩ := normalDevelopment_sound h
  exact develop_to_normal_typable cert normal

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
    | lam b =>
      exact (ne _ rfl).elim

private theorem completeDevelopment_complete_aux {m n : Term} (cert : Develop m n)
    (normal : redexes n = 0) :
    ∃ c, completeDevelopment m = some c ∧ c.1 = n := by
  induction cert with
  | var i => exact ⟨⟨.var i, .var i⟩, rfl, rfl⟩
  | @lam b B dev ih =>
    have bodyNormal : redexes B = 0 := by
      simpa [redexes] using normal
    obtain ⟨c, hc, eqc⟩ := ih bodyNormal
    refine ⟨⟨.lam c.1, .lam c.2⟩, ?_, ?_⟩
    · simp [completeDevelopment, hc]
    · simp [eqc]
  | @app f F u U left right ihf ihu =>
    obtain ⟨nf, nu, ne⟩ := app_normal normal
    cases f with
    | lam b =>
      cases left
      exact (ne _ rfl).elim
    | var i =>
      cases left
      obtain ⟨cf, hcf, eqf⟩ := ihf nf
      obtain ⟨cu, hcu, equ⟩ := ihu nu
      refine ⟨⟨.app cf.1 cu.1, .app cf.2 cu.2⟩, ?_, ?_⟩
      · simp [completeDevelopment, hcu, eqf, equ]
      · simp [eqf, equ]
    | app f v =>
      obtain ⟨cf, hcf, eqf⟩ := ihf nf
      obtain ⟨cu, hcu, equ⟩ := ihu nu
      refine ⟨⟨.app cf.1 cu.1, .app cf.2 cu.2⟩, ?_, ?_⟩
      · simp [completeDevelopment, hcf, hcu]
      · simp [eqf, equ]
  | @beta b B u U body arg positive ihb ihu =>
    have bodyNormal : redexes B = 0 :=
      normal_subst_reflect B (one U) (by simpa [inst] using normal)
    have argNormal : redexes U = 0 :=
      used_normal B (one U) (by simpa [inst] using normal) positive
    obtain ⟨cb, hcb, eqb⟩ := ihb bodyNormal
    obtain ⟨cu, hcu, equ⟩ := ihu argNormal
    have positive' : 0 < occurrences 0 cb.1 := by simpa [eqb] using positive
    refine ⟨⟨inst cb.1 cu.1, .beta cb.2 cu.2 positive'⟩, ?_, ?_⟩
    · simp [completeDevelopment, hcb, hcu, positive']
    · simp [eqb, equ]

theorem normalDevelopment_complete {m n : Term} (cert : Develop m n)
    (normal : redexes n = 0) : normalDevelopment m = some n := by
  obtain ⟨c, hc, eqc⟩ := completeDevelopment_complete_aux cert normal
  unfold normalDevelopment
  rw [hc]
  simp [eqc, normal]

theorem normalDevelopment_iff {m n : Term} :
    normalDevelopment m = some n ↔ Develop m n ∧ redexes n = 0 := by
  constructor
  · intro accepted
    obtain ⟨cert, normal⟩ := normalDevelopment_sound accepted
    exact ⟨cert, normal⟩
  · rintro ⟨cert, normal⟩
    exact normalDevelopment_complete cert normal

end FrontierResearch.Lowering.NormalHead
