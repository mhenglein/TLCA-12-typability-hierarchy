import TLCA12.Scheme

/-!
Order zero. Follow the *domain* of every arrow. Compare Xuyang Peng's
Jump argument for the other spine. We use his conversion and prefix lemmas.
-/
namespace TLCA12.Small.Left
open FomegaCollapse

variable {V W Z : List Kind} {j k : Kind}

/-- Only a free terminal variable can be affected by a substitution. -/
def drop : KVar (j::V) k → Option (KVar V k)
  | .top => none
  | .old y => some y

def leaf : {V : List Kind} → {k : Kind} → Con V k → Option (KVar V k)
  | _, _, .var y => some y
  | _, _, .arr A _ => leaf A
  | _, _, .all _ A => (leaf A).bind drop
  | _, _, .ap _ _ | _, _, .lam _ => none

def depth : {V : List Kind} → {k : Kind} → Con V k → Nat
  | _, _, .arr A _ => depth A + 1
  | _, _, .all _ A => depth A
  | _, _, .var _ | _, _, .ap _ _ | _, _, .lam _ => 0

theorem depth_ren (T : Con V k) (ρ : KRen V W) : depth (T.ren ρ) = depth T := by
  induction T generalizing W with
  | var | ap | lam => rfl
  | arr A _ ih _ => exact congrArg Nat.succ (ih ρ)
  | all _ _ ih => exact ih (ρ.lift _)

theorem leaf_ren (T : Con V k) (ρ : KRen V W) :
    leaf (T.ren ρ) = (leaf T).map fun x => ρ x := by
  induction T generalizing W with
  | var | ap | lam => rfl
  | arr _ _ ih _ => exact ih ρ
  | all j A ih =>
    rw [Con.ren,leaf,ih,leaf]
    cases leaf A with
    | none => rfl
    | some y => cases y <;> rfl

theorem depth_sub (T : Con V k) (s : KSub V W) :
    depth (T.sub s) = depth T + ((leaf T).map fun y => depth (s y)).getD 0 := by
  induction T generalizing W with
  | var => exact (Nat.zero_add _).symm
  | ap | lam => rfl
  | arr A _ ih _ =>
    rw [Con.sub,depth,ih,depth,leaf]
    omega
  | all j A ih =>
    rw [Con.sub,depth,ih,depth,leaf]
    cases leaf A with
    | none => rfl
    | some y =>
      cases y with
      | top => rfl
      | old y => simp [KSub.lift,depth_ren,drop]

theorem leaf_sub (T : Con V k) (s : KSub V W) :
    leaf (T.sub s) = (leaf T).bind fun y => leaf (s y) := by
  induction T generalizing W with
  | var | ap | lam => rfl
  | arr _ _ ih _ => exact ih s
  | all j A ih =>
    rw [Con.sub,leaf,ih,leaf]
    cases leaf A with
    | none => rfl
    | some y =>
      cases y with
      | top => rfl
      | old y =>
        simp [KSub.lift,leaf_ren,drop]
        cases leaf (s y) <;> rfl

variable {Γ : OCtx V} {A B T : Con V .star} {n q i : Nat}

/-- Every instance of an arrow that accepts depth ≥ n returns depth ≥ q. -/
inductive Guard (n q : Nat) : {V : List Kind} → Con V .star → Prop where
  | arr {V : List Kind} {A B : Con V .star}
      (ok : ∀ ⦃W : List Kind⦄ (s : KSub V W), n ≤ depth (A.sub s) → q ≤ depth (B.sub s)) :
      Guard n q (.arr A B)
  | all {V : List Kind} {j : Kind} {A : Con (j::V) .star} : Guard n q A → Guard n q (.all j A)

theorem Guard.sub (h : Guard n q T) (s : KSub V W) : Guard n q (T.sub s) := by
  induction h generalizing W with
  | arr ok =>
    exact .arr (fun ⦃_⦄ t => by rw [Con.sub_sub,Con.sub_sub]; apply ok)
  | all _ ih => exact .all (ih (s.lift _))

theorem Guard.ren (h : Guard n q T) (ρ : KRen V W) : Guard n q (T.ren ρ) := by
  rw [Con.ren_eq_sub]
  exact h.sub _

theorem Guard.apply (h : Guard n q (.arr A B)) (ha : n ≤ depth A) : q ≤ depth B := by
  cases h with
  | arr ok => simpa only [Con.sub_id] using ok KSub.identity (by rwa [Con.sub_id])

theorem opened {T : Con (j::V) .star} (b : Con V j) :
    depth T ≤ depth (T.openAt b) ∧
    ∀ y, leaf T = some (.old y) → depth (T.openAt b) = depth T ∧ leaf (T.openAt b) = some y := by
  unfold Con.openAt
  rw [depth_sub,leaf_sub]
  exact ⟨Nat.le_add_right _ _, fun y h => by rw [h]; exact ⟨rfl,rfl⟩⟩

theorem from_all {T : Con (j::V) .star} {y : KVar V .star} :
    leaf (.all j T) = some y ↔ leaf T = some (.old y) := by
  rw [leaf]
  cases leaf T with
  | none => simp
  | some x => cases x <;> simp [drop]

/-- An exposed leaf fixes the depth throughout a variable derivation. -/
theorem useInfo (h : Ranked 0 Γ (.var i) T) (get : Γ[i]? = some A) :
    depth A ≤ depth T ∧
    (∀ y, leaf A = some y → depth T = depth A ∧ leaf T = some y) ∧
    (∀ n q, Guard n q A → Guard n q T) := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var e _ =>
    cases he
    rw [get] at e
    cases e
    exact ⟨Nat.le_refl _,fun _ hf => ⟨rfl,hf⟩,fun _ _ g => g⟩
  | conv t e f ih => rw [← Jump.eq_of_conv e t.fits f]; exact ih get he
  | @gen V Γ t j T _ _ ih =>
    obtain ⟨le,fix,keep⟩ := ih (A := A.ren KRen.wk) (by simp [OCtx.wk,get]) he
    rw [depth_ren] at le fix
    refine ⟨le,fun y hy => ?_,fun n q g => .all (keep n q (g.ren _))⟩
    obtain ⟨eq,hf⟩ := fix (.old y) (by rw [leaf_ren,hy]; rfl)
    exact ⟨eq,from_all.mpr hf⟩
  | inst b _ _ ih =>
    obtain ⟨le,fix,keep⟩ := ih get he
    refine ⟨Nat.le_trans le (opened b).1,fun y hy => ?_,fun n q g => ?_⟩
    · obtain ⟨eq,hf⟩ := fix y hy
      obtain ⟨hd,hl⟩ := (opened b).2 y (from_all.mp hf)
      exact ⟨hd.trans eq,hl⟩
    · cases keep n q g with
      | all a => exact a.sub _

theorem self (h : Ranked 0 Γ (.ap (.var i) (.var i)) T) (get : Γ[i]? = some A) :
    leaf A = none ∧ (∀ q, Guard (depth A) q A → q ≤ depth T) := by
  generalize he : Tm.ap (.var i) (.var i) = v at h
  induction h with
  | lam | var => contradiction
  | @ap _ _ _ _ B C hf hx =>
    cases he
    obtain ⟨_,fix,keep⟩ := useInfo hf get
    have hb := (useInfo hx get).1
    refine ⟨?_,fun q g => (keep _ _ g).apply hb⟩
    cases hh : leaf A with
    | none => rfl
    | some x =>
      have eq : depth B + 1 = depth A := (fix x hh).1
      omega
  | @gen V Γ t j T _ _ ih =>
    obtain ⟨l,keep⟩ := ih (A := A.ren KRen.wk) (by simp [OCtx.wk,get]) he
    rw [leaf_ren,Option.map_eq_none_iff] at l
    rw [depth_ren] at keep
    exact ⟨l,fun q g => keep q (g.ren _)⟩
  | inst b _ _ ih =>
    obtain ⟨l,keep⟩ := ih get he
    exact ⟨l,fun q g => Nat.le_trans (keep q g) (opened b).1⟩
  | conv t e f ih => rw [← Jump.eq_of_conv e t.fits f]; exact ih get he

end TLCA12.Small.Left
