import FrontierResearch.Lowering.ConversionReflection
import FrontierResearch.Problem5.F1.Boundary

/-! A small set-theoretic model for the first-order fragment.

The model is used only for consistency controls.  It interprets a proper type
as a proposition and a first-order constructor kind as a function space.  The
important point is that constructor beta-conversion preserves this
interpretation, so a closed derivation cannot inhabit `∀α.α`.
-/
namespace FrontierResearch.Lowering.Inhabitation

open Problem5 Problem5.Omega

def Sem : Kind → Type
  | .star => Prop
  | .arr k j => Sem k → Sem j

inductive KEnv : List Kind → Type where
  | nil : KEnv []
  | cons {k : Kind} {d : List Kind} : Sem k → KEnv d → KEnv (k :: d)

def lookup : (ρ : KEnv d) → {i : Nat} → {k : Kind} → d[i]? = some k → Sem k
  | .cons x _, 0, _, h => by cases h; exact x
  | .cons _ ρ, i + 1, k, h => lookup ρ (i := i) (k := k) h
  | .nil, _, _, h => by simp at h

def defaultSem : (k : Kind) → Sem k
  | .star => False
  | .arr k j => fun _ => defaultSem j

def interpAt (ρ : KEnv d) (k : Kind) : Ty → Sem k
  | .var i => if h : d[i]? = some k then lookup ρ h else defaultSem k
  | .arr a b => match k with
    | .star => interpAt ρ .star a → interpAt ρ .star b
    | .arr dom cod => defaultSem (.arr dom cod)
  | .all q b => match k with
    | .star => ∀ x : Sem q, interpAt (.cons x ρ) .star b
    | .arr dom cod => defaultSem (.arr dom cod)
  | .abs q b => match k with
    | .arr .star j => fun x => interpAt (.cons x ρ) j b
    | .arr (.arr dom cod) j => defaultSem (.arr (.arr dom cod) j)
    | .star => defaultSem .star
  | .app f a => interpAt ρ (.arr .star k) f (interpAt ρ .star a)

theorem interp_rename
    (h : F1.HasKind d t k) (r : Nat → Nat) (ρ : KEnv d) (σ : KEnv e)
    (hr : ∀ {i q}, d[i]? = some q → e[r i]? = some q)
    (hs : ∀ {i q} (hd : d[i]? = some q),
      lookup σ (hr hd) = lookup ρ hd) :
    interpAt σ k (t.rename r) = interpAt ρ k t := by
  induction t generalizing d e k r ρ σ with
  | var i =>
      cases h with
      | @var d i k hv _ =>
          have hv' := hr hv
          simp only [Ty.rename, interpAt, hv, hv', ↓reduceIte]
          simpa using hs hv
  | arr a b ia ib =>
      cases h with
      | @arr d a b ha hb =>
          simp only [Ty.rename, interpAt]
          rw [ia ha r ρ σ hr hs, ib hb r ρ σ hr hs]
  | all q b ih =>
      cases h with
      | @all q d b _ hb =>
          simp only [Ty.rename, interpAt]
          apply propext
          constructor <;> intro hval x
          · have heq := ih hb (upRen r) (.cons x ρ) (.cons x σ) (by
              intro i j hi
              cases i with
              | zero => simpa [upRen] using hi
              | succ i => simpa [upRen] using hr hi) (by
              intro i j hi
              cases i with
              | zero => rfl
              | succ i => exact hs hi)
            rw [← heq]
            exact hval x
          · have heq := ih hb (upRen r) (.cons x ρ) (.cons x σ) (by
              intro i j hi
              cases i with
              | zero => simpa [upRen] using hi
              | succ i => simpa [upRen] using hr hi) (by
              intro i j hi
              cases i with
              | zero => rfl
              | succ i => exact hs hi)
            rw [heq]
            exact hval x
  | abs q b ih =>
      cases h with
      | @abs j d b _ hb =>
          simp only [Ty.rename, interpAt]
          funext x
          exact ih hb (upRen r) (.cons x ρ) (.cons x σ) (by
            intro i l hi
            cases i with
            | zero => simpa [upRen] using hi
            | succ i => simpa [upRen] using hr hi) (by
            intro i l hi
            cases i with
            | zero => rfl
            | succ i => exact hs hi)
  | app f a ihf iha =>
      cases h with
      | @app j d f a _ hf ha =>
          simp only [Ty.rename, interpAt]
          rw [ihf hf r ρ σ hr hs, iha ha r ρ σ hr hs]

theorem kind_rename_succ (h : F1.HasKind d t k) :
    F1.HasKind (q :: d) (t.rename Nat.succ) k := by
  rw [← ConversionNormal.substVarRename]
  exact F1.Boundary.kind_subst h (fun {_ _} hi _ => .var hi)

theorem lookup_zero (x : Sem k) (ρ : KEnv d) :
    lookup (.cons x ρ) (i := 0) (k := k) rfl = x := by rfl

theorem lookup_succ {ρ : KEnv d} {i : Nat} {k q : Kind}
    (h : d[i]? = some k) (x : Sem q) :
    lookup (.cons x ρ) (i := i + 1) (k := k) (by simpa using h) = lookup ρ h := by
  cases i <;> rfl

theorem lift_subst_kind [F1.FirstKind p]
    {d e : List Kind} {s : Nat → Ty}
    (hsk : ∀ {i q}, d[i]? = some q → F1.HasKind e (s i) q) :
    ∀ {i q}, (p :: d)[i]? = some q → F1.HasKind (p :: e) (liftSub s i) q := by
  intro i q hi
  cases i with
  | zero =>
      cases hi
      exact @F1.HasKind.var (p :: e) 0 p rfl inferInstance
  | succ i =>
      exact kind_rename_succ (hsk (by simpa using hi))

theorem lift_subst_val
    {d e : List Kind} {s : Nat → Ty} (ρ : KEnv d) (σ : KEnv e)
    (hsk : ∀ {i q}, d[i]? = some q → F1.HasKind e (s i) q)
    (hval : ∀ {i q} (hd : d[i]? = some q),
      interpAt σ q (s i) = lookup ρ hd) (x : Sem p) :
    ∀ {i q} (hi : (p :: d)[i]? = some q),
      interpAt (.cons x σ) q (liftSub s i) = lookup (.cons x ρ) hi := by
  intro i q hi
  cases i with
  | zero =>
      cases hi
      simp [liftSub, interpAt, lookup]
  | succ i =>
      have hdi : d[i]? = some q := by simpa using hi
      have heq := interp_rename (d := e) (t := s i) (k := q)
        (e := p :: e) (hsk hdi) Nat.succ (ρ := σ)
        (σ := .cons x σ)
        (fun {_ _} h => by simpa using h)
        (fun {_ _} h => by
          simpa using (lookup_succ h x))
      calc
        interpAt (.cons x σ) q (liftSub s (i + 1)) =
            interpAt (.cons x σ) q ((s i).rename Nat.succ) := by rfl
        _ = lookup ρ hdi := heq.trans (hval hdi)
        _ = lookup (.cons x ρ) hi := by
          symm
          simpa using (lookup_succ (ρ := ρ) hdi x)

theorem interp_subst
    (h : F1.HasKind d t k) (s : Nat → Ty) (e : List Kind)
    (ρ : KEnv d) (σ : KEnv e)
    (hsk : ∀ {i q}, d[i]? = some q → F1.HasKind e (s i) q)
    (hval : ∀ {i q} (hd : d[i]? = some q),
      interpAt σ q (s i) = lookup ρ hd) :
    interpAt σ k (t.subst s) = interpAt ρ k t := by
  induction t generalizing d e k s ρ σ with
  | var i =>
      cases h with
      | @var d i k hv _ =>
          simp only [Ty.subst, interpAt, hv, ↓reduceIte]
          simpa using hval hv
  | arr a b ia ib =>
      cases h with
      | @arr d a b ha hb =>
          simp only [Ty.subst, interpAt]
          rw [ia ha s e ρ σ hsk hval, ib hb s e ρ σ hsk hval]
  | all q b ih =>
      cases h with
      | @all q d b _ hb =>
          simp only [Ty.subst, interpAt]
          apply propext
          constructor <;> intro hval' x
          · have heq := ih hb (liftSub s) (q :: e) (.cons x ρ) (.cons x σ)
              (lift_subst_kind (p := q) hsk)
              (lift_subst_val (p := q) (ρ := ρ) (σ := σ) hsk hval x)
            rw [← heq]
            exact hval' x
          · have heq := ih hb (liftSub s) (q :: e) (.cons x ρ) (.cons x σ)
              (lift_subst_kind (p := q) hsk)
              (lift_subst_val (p := q) (ρ := ρ) (σ := σ) hsk hval x)
            rw [heq]
            exact hval' x
  | abs q b ih =>
      cases h with
      | @abs j d b _ hb =>
          simp only [Ty.subst, interpAt]
          funext x
          exact ih hb (liftSub s) (.star :: e) (.cons x ρ) (.cons x σ)
            (lift_subst_kind (p := .star) hsk)
            (lift_subst_val (p := .star) (ρ := ρ) (σ := σ) hsk hval x)
  | app f a ihf iha =>
      cases h with
      | @app j d f a _ hf ha =>
          simp only [Ty.subst, interpAt]
          rw [ihf hf s e ρ σ hsk hval, iha ha s e ρ σ hsk hval]

theorem first_context_kind (hd : F1.FirstContext d)
    {i : Nat} {q : Kind} (hi : d[i]? = some q) : F1.FirstKind q := by
  cases d with
  | nil => simp at hi
  | cons k d =>
      change F1.FirstKind k ∧ F1.FirstContext d at hd
      cases i with
      | zero => cases hi; exact hd.1
      | succ i => exact first_context_kind hd.2 (by simpa using hi)

theorem interp_instantiate [F1.FirstKind q]
    (hd : F1.FirstContext d) (h : F1.HasKind (q :: d) b k)
    (ha : F1.HasKind d a q) (ρ : KEnv d) :
    interpAt ρ k (instantiate b a) =
      interpAt (.cons (interpAt ρ q a) ρ) k b := by
  let s : Nat → Ty := fun
    | 0 => a
    | n + 1 => .var n
  have hsub := interp_subst h s d (.cons (interpAt ρ q a) ρ) ρ
    (by
      intro i q' hi
      cases i with
      | zero => cases hi; exact ha
      | succ i =>
          have hdi : d[i]? = some q' := by simpa using hi
          letI := first_context_kind hd hdi
          exact .var hdi)
    (by
      intro i q' hi
      cases i with
      | zero =>
          cases hi
          simp [s, interpAt, lookup]
      | succ i =>
          have hdi : d[i]? = some q' := by simpa using hi
          change interpAt ρ q' (.var i) =
            lookup (.cons (interpAt ρ q a) ρ) hi
          rw [show interpAt ρ q' (.var i) = lookup ρ hdi by
            simp [interpAt, hdi]]
          symm
          simpa using (lookup_succ (ρ := ρ) hdi (interpAt ρ q a)))
  change interpAt ρ k (Ty.subst s b) =
    interpAt (.cons (interpAt ρ q a) ρ) k b
  exact hsub

theorem interp_conv (hd : F1.FirstContext d) (h : F1.Conv d k a b)
    (ρ : KEnv d) : interpAt ρ k a = interpAt ρ k b := by
  induction h with
  | refl hk => rfl
  | sym h ih => exact (ih hd ρ).symm
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ hd ρ).trans (ih₂ hd ρ)
  | beta hb ha hr =>
      simpa [interpAt] using (interp_instantiate hd hb ha ρ).symm
  | arr h₁ h₂ ih₁ ih₂ =>
      simp only [interpAt]
      rw [ih₁ hd ρ, ih₂ hd ρ]
  | all h ih =>
      simp only [interpAt]
      apply propext
      constructor <;> intro hval x
      · rw [← ih ⟨inferInstance, hd⟩ (.cons x ρ)]
        exact hval x
      · rw [ih ⟨inferInstance, hd⟩ (.cons x ρ)]
        exact hval x
  | abs h ih =>
      simp only [interpAt]
      funext x
      exact ih ⟨inferInstance, hd⟩ (.cons x ρ)
  | app h₁ h₂ ih₁ ih₂ =>
      simp only [interpAt]
      rw [ih₁ hd ρ, ih₂ hd ρ]

inductive TEnv (ρ : KEnv d) : List Ty → Prop where
  | nil : TEnv ρ []
  | cons {a : Ty} {g : List Ty} :
      interpAt ρ .star a → TEnv ρ g → TEnv ρ (a :: g)

def lookupT : (env : TEnv ρ g) → {i : Nat} → {a : Ty} →
    g[i]? = some a → interpAt ρ .star a
  | .cons x _, 0, _, h => by cases h; exact x
  | .cons _ env, i + 1, a, h => lookupT env (i := i) (a := a) h
  | .nil, _, _, h => by simp at h

theorem shiftTEnv (hg : ∀ t ∈ g, F1.HasKind d t .star)
    (ρ : KEnv d) (env : TEnv ρ g) (x : Sem q) :
    TEnv (.cons x ρ) (g.map (Ty.rename Nat.succ)) := by
  revert hg
  induction env with
  | nil =>
      intro hg
      exact .nil
  | @cons a g y env ih =>
      intro hg
      apply TEnv.cons
      · have ha := hg a (by simp)
        have heq := interp_rename ha Nat.succ ρ (.cons x ρ)
          (fun {_ _} h => by simpa using h)
          (fun {_ _} h => by simpa using (lookup_succ (ρ := ρ) h x))
        rw [heq]
        exact y
      · apply ih
        intro t ht
        exact hg t (by simp [ht])

theorem sound (h : F1.HasType d g m a) (hd : F1.FirstContext d)
    (hg : ∀ t ∈ g, F1.HasKind d t .star)
    (ρ : KEnv d) (env : TEnv ρ g) : interpAt ρ .star a := by
  revert hd hg ρ env
  induction h with
  | var hv hk =>
      intro hd hg ρ env
      simpa only [interpAt, hv] using lookupT env hv
  | lam ha hm ih =>
      intro hd hg ρ env
      simp only [interpAt]
      intro x
      apply ih hd
      · intro t ht
        simp only [List.mem_cons] at ht
        cases ht with
        | inl hhead => simpa [hhead] using ha
        | inr htail => exact hg t htail
      · exact TEnv.cons x env
  | app hf hu ihf ihu =>
      intro hd hg ρ env
      have hfun := ihf hd hg ρ env
      have harg := ihu hd hg ρ env
      exact hfun harg
  | gen hm ih =>
      intro hd hg ρ env
      simp only [interpAt]
      intro x
      apply ih ⟨inferInstance, hd⟩
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact kind_rename_succ (hg u hu)
      · exact shiftTEnv hg ρ env x
  | @inst d' g' m' k b a hm ha ih =>
      intro hd hg ρ env
      have hkind := F1.Boundary.typing_is_proper hm
      cases hkind with
      | all hb =>
          have hfun := ih hd hg ρ env
          have hbody := hfun (interpAt ρ k a)
          rw [interp_instantiate hd hb ha ρ]
          exact hbody
  | conv hm hc hb ih =>
      intro hd hg ρ env
      have hm' := ih hd hg ρ env
      rw [← interp_conv hd hc ρ]
      exact hm'

theorem interp_var_zero (x : Sem k) (ρ : KEnv d) :
    interpAt (.cons x ρ) k (.var 0) = x := by
  simp [interpAt, lookup]

theorem interp_var_succ (x : Sem p) (ρ : KEnv d)
    {i : Nat} {k : Kind} (h : d[i]? = some k) :
    interpAt (.cons x ρ) k (.var (i + 1)) = lookup ρ h := by
  change (if h' : (p :: d)[i + 1]? = some k then
      lookup (.cons x ρ) h' else defaultSem k) = lookup ρ h
  rw [dif_pos (by simpa using h)]
  simpa using (lookup_succ (ρ := ρ) h x)

theorem interp_var_one (x y : Prop) :
    interpAt (.cons (k := .star) x (.cons (k := .star) y KEnv.nil))
      .star (.var 1) = y := by
  have h1 := interp_var_succ (p := .star) x
    (.cons (k := .star) y KEnv.nil) (k := .star) (i := 0) (by rfl)
  have h2 := lookup_zero (k := .star) y KEnv.nil
  simpa using h1.trans h2

def bottomType : Ty := .all .star (.var 0)

def independentType : Ty :=
  .all .star (.all .star (.arr (.var 0) (.var 1)))

def mergedType : Ty := .all .star (.arr (.var 0) (.var 0))

theorem no_closed_bottom (m : Term) :
    ¬ F1.HasType [] [] m bottomType := by
  intro h
  have hs := sound h (by simp [F1.FirstContext]) (by simp)
    (KEnv.nil) (TEnv.nil)
  change (∀ p : Prop,
    interpAt (.cons (k := .star) p KEnv.nil) .star (.var 0)) at hs
  have hall : ∀ p : Prop, p := by
    intro p
    have hp := hs p
    rw [interp_var_zero (k := .star) p KEnv.nil] at hp
    exact hp
  exact hall False

theorem no_closed_independent (m : Term) :
    ¬ F1.HasType [] [] m independentType := by
  intro h
  have hs := sound h (by simp [F1.FirstContext]) (by simp)
    (KEnv.nil) (TEnv.nil)
  change (∀ y : Prop, ∀ x : Prop,
    interpAt (.cons (k := .star) x (.cons (k := .star) y KEnv.nil))
        .star (.var 0) →
      interpAt (.cons (k := .star) x (.cons (k := .star) y KEnv.nil))
        .star (.var 1)) at hs
  have hbad : ∀ y : Prop, ∀ x : Prop, x → y := by
    intro y x hx
    have hx' : interpAt (.cons (k := .star) x
        (.cons (k := .star) y KEnv.nil)) .star (.var 0) := by
      have hx0 := hx
      rw [← interp_var_zero (k := .star) x
        (.cons (k := .star) y KEnv.nil)] at hx0
      exact hx0
    have hy' := hs y x hx'
    rw [interp_var_one x y] at hy'
    exact hy'
  exact (hbad False True) True.intro

theorem positive_identity :
    F1.HasType [] [] Term.identity mergedType := by
  simpa [mergedType] using F1.polymorphicIdentity

def sourceUnary : Kind := .arr .star .star
def sourceHigh : Kind := .arr sourceUnary .star
def sourceI : Ty := .abs .star (.var 0)
def sourceI' : Ty :=
  .abs .star (.app (.abs .star (.var 1)) (.var 0))
def sourceType : Ty :=
  .all sourceHigh
    (.arr (.app (.var 0) sourceI) (.app (.var 0) sourceI'))

theorem sourceI_kind : Omega.HasKind [] sourceI sourceUnary :=
  .abs (.var rfl)

theorem sourceI'_kind : Omega.HasKind [] sourceI' sourceUnary :=
  .abs (.app (.abs (.var rfl)) (.var rfl))

theorem sourceI_conv : Omega.Conv sourceI sourceI' :=
  .sym (.abs .beta)

theorem source_identity :
    Omega.HasType [] [] Term.identity sourceType := by
  apply Omega.HasType.gen
  apply Omega.HasType.lam
  · exact .app (.var rfl) (.abs (.var rfl))
  · have hA : Omega.HasKind [sourceHigh]
        (.app (.var 0) sourceI) .star :=
        .app (.var rfl) (.abs (.var rfl))
    have hB : Omega.HasKind [sourceHigh]
        (.app (.var 0) sourceI') .star :=
        .app (.var rfl) (.abs (.app (.abs (.var rfl)) (.var rfl)))
    exact Omega.HasType.conv (.var rfl hA)
      (.app .refl sourceI_conv) hB

end FrontierResearch.Lowering.Inhabitation
