import FrontierResearch.Lowering.Producers

/-! Source-only canonical forms for a finite table of closed saturated spines.

This file deliberately keeps the raw source conversion in `Fits` and delays
the source-to-target bridge.  A `Policy` fixes finitely many observations at
each constructor kind; `Canon` records only variables, arrows, and those same
quantifiers in the source world.
-/
namespace FrontierResearch.Lowering.SourceForms

open Problem5 Problem5.Omega
open ProducersSyntax
open Producers
open FiniteClients (renameDepth)

structure Policy where
  count : Kind → Nat
  obs : (k : Kind) → Fin (count k) → Observation k
  normal : ∀ k i n, ConversionNormal.BetaNormal ((obs k i).apply (.var n))
  unique : ∀ k (i j : Fin (count k)),
    (obs k i).apply (.var 0) = (obs k j).apply (.var 0) → i = j

def frame (p : Policy) (k : Kind) : Binder :=
  ⟨k, p.count k, p.obs k⟩

def world (p : Policy) (d : List Kind) : List Binder :=
  d.map (frame p)

theorem source_kinds (p : Policy) (d : List Kind) :
    kinds .source (world p d) = d := by
  induction d with
  | nil => rfl
  | cons k d ih =>
      simp only [world, List.map, kinds, frame]
      simpa [world] using ih

inductive Shape (p : Policy) : List Kind → Ty → Prop where
  | var {d n k i} (head : d[n]? = some k) :
      Shape p d ((p.obs k i).apply (.var n))
  | arr {d a b} : Shape p d a → Shape p d b → Shape p d (.arr a b)
  | all {d k b} : Shape p (k :: d) b → Shape p d (.all k b)

def Fits (p : Policy) (d : List Kind) (t : Ty) : Prop :=
  ∃ n, Shape p d n ∧ Conv t n

def columnAt (p : Policy) : (d : List Kind) → (n : Nat) →
    (k : Kind) → d[n]? = some k → Fin (p.count k) → Column (world p d)
  | [], _, _, h, _ => by simp at h
  | k :: d, 0, k', h, i => by
      have : k = k' := Option.some.inj h
      subst k'
      exact .here i
  | k :: d, n + 1, k', h, i =>
      .there (columnAt p d n k' (by simpa using h) i)

def insertIndex : List Kind → Nat → Nat
  | [], n => n + 1
  | _ :: _, 0 => 0
  | _ :: d, n + 1 => insertIndex d n + 1

def insertColumn (p : Policy) : (pre d : List Kind) →
    (k : Kind) → Column (world p (pre ++ d)) →
      Column (world p (pre ++ k :: d))
  | [], d, k, i => .there i
  | q :: pre, d, k, .here i => .here i
  | q :: pre, d, k, .there i =>
      .there (insertColumn p pre d k i)

theorem insertColumn_cons_there (p : Policy) (x : Kind) (pre d : List Kind)
    (k : Kind) (i : Column (world p (pre ++ d))) :
    insertColumn p (x :: pre) d k (.there i) =
      .there (insertColumn p pre d k i) := by
  rfl

theorem insertColumn_cons_eq (p : Policy) (x : Kind) (pre d : List Kind)
    (k : Kind) :
    insertColumn p (x :: pre) d k =
      liftRen (insertColumn p pre d k) := by
  funext i
  cases i <;> rfl

theorem columnAt_surjective (p : Policy) (d : List Kind)
    (col : Column (world p d)) :
    ∃ (n : Nat) (q : Kind) (i : Fin (p.count q)) (h : d[n]? = some q),
      col = columnAt p d n q h i := by
  induction d with
  | nil => cases col
  | cons q d ih =>
      cases col with
      | here i =>
          exact ⟨0, q, i, rfl, rfl⟩
      | there col =>
          obtain ⟨n, l, i, h, e⟩ := ih col
          refine ⟨n + 1, l, i, ?_, ?_⟩
          · simpa using h
          · simp only [columnAt]
            rw [e]

theorem insertIndex_head (pre d : List Kind) (k q : Kind) (n : Nat)
    (h : (pre ++ d)[n]? = some q) :
    (pre ++ k :: d)[insertIndex pre n]? = some q := by
  induction pre generalizing n d with
  | nil => simpa [insertIndex] using h
  | cons x pre ih =>
      cases n with
      | zero =>
          have : x = q := Option.some.inj h
          subst q
          rfl
      | succ n =>
          simpa [insertIndex] using ih (n := n) (d := d) (by simpa using h)

theorem insertColumn_columnAt (p : Policy) (pre d : List Kind)
    (k q : Kind) (n : Nat) (h : (pre ++ d)[n]? = some q)
    (i : Fin (p.count q)) :
    insertColumn p pre d k (columnAt p (pre ++ d) n q h i) =
      columnAt p (pre ++ k :: d) (insertIndex pre n) q
        (insertIndex_head pre d k q n h) i := by
  induction pre generalizing n d with
  | nil => rfl
  | cons x pre ih =>
      cases n with
      | zero =>
          have : x = q := Option.some.inj h
          subst q
          rfl
      | succ n =>
          simp only [List.cons_append] at h ⊢
          simp only [columnAt, insertIndex]
          have hi := ih (n := n) (d := d) (by simpa using h)
          rw [insertColumn_cons_there]
          simpa [world, List.map, List.append_assoc] using
            congrArg Column.there hi

theorem ty_rename_app (f a : Ty) (r : Nat → Nat) :
    (f.app a).rename r = .app (f.rename r) (a.rename r) := by
  induction f with
  | var => rfl
  | arr f g ihf ihg => simp [Ty.rename, ihf, ihg]
  | all k b ih => simp [Ty.rename, ih]
  | abs k b ih => simp [Ty.rename, ih]
  | app f g ihf ihg => simp [Ty.rename, ihf, ihg]

theorem observation_rename (o : Observation k) (f : Ty) :
    (o.apply f).rename Nat.succ = o.apply (f.rename Nat.succ) := by
  induction o generalizing f with
  | done => rfl
  | arg a kind rest ih =>
      simp only [Observation.apply]
      rw [ih]
      have ha : a.rename Nat.succ = a := by
        rw [← ConversionNormal.substVarRename]
        exact Shared.closed_omega_sub kind _
      rw [ty_rename_app, ha]

theorem columnAt_source (p : Policy) (d : List Kind) (n : Nat)
    (k : Kind) (h : d[n]? = some k) (i : Fin (p.count k)) :
    (columnAt p d n k h i).realize .source =
      (p.obs k i).apply (.var n) := by
  induction d generalizing n k with
  | nil => simp at h
  | cons q d ih =>
      cases n with
      | zero =>
          have : q = k := Option.some.inj h
          subst k
          rfl
      | succ n =>
          change Ty.rename Nat.succ
            ((columnAt p d n k (by simpa using h) i).realize .source) =
            (p.obs k i).apply (.var (n + 1))
          rw [ih (n := n) (k := k) (by simpa using h)]
          simpa [Ty.rename] using observation_rename (p.obs k i) (.var n)

inductive Canon (p : Policy) : (d : List Kind) → Code (world p d) → Prop where
  | var {d n k i} (head : d[n]? = some k) :
      Canon p d (.var (columnAt p d n k head i))
  | arr {d a b} : Canon p d a → Canon p d b → Canon p d (.arr a b)
  | all {d k a} : Canon p (k :: d) a →
      Canon p d (.all (frame p k) a)

def spine (t : Ty) (args : List Ty) : Ty × List Ty :=
  match t with
  | .app f a => spine f (a :: args)
  | _ => (t, args)

def splitHead (t : Ty) : Ty × List Ty := spine t []

def observationArgs : Observation k → List Ty
  | .done => []
  | .arg a _ rest => a :: observationArgs rest

def applyArgs (f : Ty) : List Ty → Ty
  | [] => f
  | a :: args => applyArgs (.app f a) args

theorem observation_apply_args (o : Observation k) (f : Ty) :
    o.apply f = applyArgs f (observationArgs o) := by
  induction o generalizing f with
  | done => rfl
  | arg a _ rest ih =>
      simp only [Observation.apply, observationArgs, applyArgs]
      exact ih (.app f a)

theorem spine_applyArgs (f : Ty) (args acc : List Ty) :
    spine (applyArgs f args) acc = spine f (args ++ acc) := by
  induction args generalizing f acc with
  | nil => rfl
  | cons a args ih =>
      simp only [applyArgs, List.cons_append]
      rw [ih (f := .app f a)]
      rfl

theorem splitHead_observation (o : Observation k) (n : Nat) :
    splitHead (o.apply (.var n)) =
      (.var n, observationArgs o) := by
  rw [observation_apply_args]
  change spine (applyArgs (.var n) (observationArgs o)) [] = _
  rw [spine_applyArgs]
  simp [spine]

theorem observation_eq_at_zero {o₁ o₂ : Observation k} {n m : Nat}
    (h : o₁.apply (.var n) = o₂.apply (.var m)) :
    o₁.apply (.var 0) = o₂.apply (.var 0) := by
  have hs := congrArg splitHead h
  rw [splitHead_observation, splitHead_observation] at hs
  have hn : (.var n : Ty) = .var m := congrArg Prod.fst hs
  have ha : observationArgs o₁ = observationArgs o₂ := congrArg Prod.snd hs
  have nm : n = m := Ty.var.inj hn
  subst m
  rw [observation_apply_args, observation_apply_args, ha]

theorem columnAt_eq_of_source_eq (p : Policy) (d : List Kind)
    (n m : Nat) (k l : Kind) (h : d[n]? = some k) (h' : d[m]? = some l)
    (i : Fin (p.count k)) (j : Fin (p.count l))
    (eq : (p.obs k i).apply (.var n) = (p.obs l j).apply (.var m)) :
    columnAt p d n k h i = columnAt p d m l h' j := by
  have hs := congrArg splitHead eq
  rw [splitHead_observation, splitHead_observation] at hs
  have hn : (.var n : Ty) = .var m := congrArg Prod.fst hs
  have nm : n = m := Ty.var.inj hn
  subst m
  have kl : k = l := Option.some.inj (h.symm.trans h')
  subst l
  have ij : i = j := p.unique k i j (observation_eq_at_zero eq)
  subst j
  rfl

theorem observation_ne_arr (o : Observation k) (n : Nat) :
    (o.apply (.var n) : Ty) ≠ .arr a b := by
  intro h
  have hs := congrArg splitHead h
  rw [splitHead_observation] at hs
  have hh := congrArg Prod.fst hs
  cases hh

theorem observation_ne_all (o : Observation k) (n : Nat) :
    (o.apply (.var n) : Ty) ≠ .all q b := by
  intro h
  have hs := congrArg splitHead h
  rw [splitHead_observation] at hs
  have hh := congrArg Prod.fst hs
  cases hh

theorem columnAt_ne_arr (p : Policy) (d : List Kind) (n : Nat)
    (k : Kind) (h : d[n]? = some k) (i : Fin (p.count k)) :
    (columnAt p d n k h i).realize .source ≠ .arr a b := by
  rw [columnAt_source]
  exact observation_ne_arr (p.obs k i) n

theorem columnAt_ne_all (p : Policy) (d : List Kind) (n : Nat)
    (k : Kind) (h : d[n]? = some k) (i : Fin (p.count k)) :
    (columnAt p d n k h i).realize .source ≠ .all q b := by
  rw [columnAt_source]
  exact observation_ne_all (p.obs k i) n

theorem canon_normal (p : Policy) {d : List Kind}
    {c : Code (world p d)} (h : Canon p d c) :
    ConversionNormal.BetaNormal (c.realize .source) := by
  induction h with
  | var head =>
      simpa only [Code.realize, columnAt_source] using
        p.normal _ _ _
  | arr _ _ ia ib => exact .arr ia ib
  | @all d k a h ih =>
      simpa only [Code.realize, Binder.wrap, frame] using (.all ih)

theorem canon_source_injective (p : Policy) {d : List Kind}
    {a b : Code (world p d)} (ha : Canon p d a) (hb : Canon p d b)
    (eq : a.realize .source = b.realize .source) : a = b := by
  induction ha with
  | @var d n k i head =>
      cases b with
      | fixed c hk => cases hb
      | var col =>
          cases hb with
          | @var d n' k' i' head' =>
              have eqObs : (p.obs k i).apply (.var n) =
                  (p.obs k' i').apply (.var n') := by
                change (columnAt p d n k head i).realize .source =
                  (columnAt p d n' k' head' i').realize .source at eq
                simpa only [columnAt_source] using eq
              have cols := columnAt_eq_of_source_eq p d n n' k k'
                head head' i i' eqObs
              exact congrArg Code.var cols
      | arr c₁ c₂ =>
          cases hb with
          | arr hb₁ hb₂ =>
              exfalso
              apply columnAt_ne_arr p _ n k head i
              simpa only [Code.realize] using eq
      | all binder body =>
          cases hb with
          | all hbbody =>
              exfalso
              apply columnAt_ne_all p _ n k head i
              simpa only [Code.realize, Binder.wrap, frame] using eq
  | arr ha₁ ha₂ ih₁ ih₂ =>
      cases b with
      | fixed c hk => cases hb
      | var col =>
          cases hb with
          | @var d n k i head =>
              exfalso
              apply columnAt_ne_arr p _ n k head i
              simpa only [Code.realize] using eq.symm
      | arr b₁ b₂ =>
          cases hb with
          | arr hb₁ hb₂ =>
              injection eq with eq₁ eq₂
              have e₁ := ih₁ hb₁ eq₁
              have e₂ := ih₂ hb₂ eq₂
              cases e₁
              cases e₂
              rfl
      | all binder body =>
          cases hb with
          | all hbbody =>
              simp only [Code.realize, Binder.wrap, frame] at eq
              cases eq
  | @all d k a ha ih =>
      cases b with
      | fixed c hk => cases hb
      | var col =>
          cases hb with
          | @var d n k i head =>
              exfalso
              apply columnAt_ne_all p _ n k head i
              simpa only [Code.realize, Binder.wrap, frame] using eq.symm
      | arr b₁ b₂ =>
          cases hb with
          | arr hb₁ hb₂ =>
              simp only [Code.realize, Binder.wrap, frame] at eq
              cases eq
      | all binder body =>
          cases hb with
          | @all d l b hb =>
              injection eq with eqKind eqBody
              cases eqKind
              have e := ih hb eqBody
              cases e
              rfl

theorem coherent (p : Policy) {d : List Kind}
    {a b : Code (world p d)} (ha : Canon p d a) (hb : Canon p d b)
    (eq : Conv (a.realize .source) (b.realize .source)) : a = b := by
  obtain ⟨w, h₁, h₂⟩ := ConversionCore.convJoin eq
  have ea := ConversionNormal.normalStarEq (canon_normal p ha) h₁
  have eb := ConversionNormal.normalStarEq (canon_normal p hb) h₂
  apply canon_source_injective p ha hb
  exact ea.symm.trans eb

theorem canon_insert (p : Policy) (pre d : List Kind) (k : Kind)
    {a : Code (world p (pre ++ d))} (h : Canon p (pre ++ d) a) :
    Canon p (pre ++ k :: d) (a.rename (insertColumn p pre d k)) := by
  let D := pre ++ d
  have hD : Canon p D a := by simpa [D] using h
  clear h
  have aux : ∀ {D : List Kind} {a : Code (world p D)}, Canon p D a →
      ∀ (pre d : List Kind) (hrel : D = pre ++ d),
      Canon p (pre ++ k :: d)
        ((hrel ▸ a).rename (insertColumn p pre d k)) := by
    intro D a hcan
    induction hcan with
    | @var oldD n q i head =>
        intro pre d hrel
        cases hrel
        have hc := insertColumn_columnAt p pre d k q n head i
        change Canon p (pre ++ k :: d)
          (.var (insertColumn p pre d k (columnAt p (pre ++ d) n q head i)))
        rw [hc]
        exact .var (insertIndex_head pre d k q n head)
    | arr _ _ ih₁ ih₂ =>
        intro pre d hrel
        cases hrel
        simpa only [Code.rename] using
          (.arr (ih₁ pre d rfl) (ih₂ pre d rfl))
    | @all oldD q a h ih =>
        intro pre d hrel
        cases hrel
        change Canon p (pre ++ k :: d)
          (.all (frame p q)
            (a.rename (liftRen (insertColumn p pre d k))))
        have hi := ih (q :: pre) d (by simp)
        rw [insertColumn_cons_eq p q pre d k] at hi
        exact .all hi
  exact aux hD pre d rfl

theorem weaken (p : Policy) {d : List Kind} {k : Kind}
    {a : Code (world p d)} (h : Canon p d a) :
    Canon p (k :: d) (a.rename (Column.there (b := frame p k))) := by
  change Canon p (k :: d) (a.rename (insertColumn p [] d k))
  exact canon_insert p [] d k h

theorem canon_substitute_aux (p : Policy) :
    ∀ {u : List Kind} {a : Code (world p u)}, Canon p u a →
      ∀ {v : List Kind} (σ : Column (world p u) → Code (world p v)),
        (∀ i, Canon p v (σ i)) →
          Canon p v (a.substitute σ) := by
  intro u a h
  induction h with
  | @var u n q i head =>
      intro v σ hs
      exact hs _
  | arr _ _ ih₁ ih₂ =>
      intro v σ hs
      exact .arr (ih₁ σ hs) (ih₂ σ hs)
  | @all u q a h ih =>
      intro v σ hs
      apply Canon.all
      apply ih (v := q :: v) (liftAssignment σ)
      intro col
      cases col with
      | here j =>
          change Canon p (q :: v) (.var (.here j))
          exact .var (p := p) (d := q :: v) (n := 0) (k := q)
            (i := j) (by simp [frame])
      | there col =>
          change Canon p (q :: v)
            ((σ col).rename (Column.there (b := frame p q)))
          exact weaken p (hs col)

theorem substituted (p : Policy) {d : List Kind} {k : Kind}
    {a : Code (world p (k :: d))}
    {out : Fin (p.count k) → Code (world p d)}
    (h : Canon p (k :: d) a)
    (hout : ∀ i, Canon p d (out i)) :
    Canon p d (a.substitute (assign out)) := by
  apply canon_substitute_aux p h (assign out)
  intro col
  cases col with
  | here i => exact hout i
  | there col =>
      obtain ⟨n, q, j, head, e⟩ := columnAt_surjective p d col
      change Canon p d (.var col)
      rw [e]
      exact .var head

theorem shape_canon (p : Policy) (h : Shape p d t) :
    ∃ c : Code (world p d), Canon p d c ∧ t = c.realize .source := by
  induction h with
  | @var d n k i head =>
      refine ⟨Code.var (columnAt p d n k head i), .var head, ?_⟩
      change (p.obs k i).apply (.var n) =
        (columnAt p d n k head i).realize .source
      exact (columnAt_source p d n k head i).symm
  | arr _ _ ia ib =>
      obtain ⟨a, ha, ea⟩ := ia
      obtain ⟨b, hb, eb⟩ := ib
      refine ⟨.arr a b, .arr ha hb, ?_⟩
      simp only [Code.realize]
      rw [ea, eb]
  | @all d k b h ih =>
      obtain ⟨a, ha, ea⟩ := ih
      refine ⟨.all (frame p _) a, .all ha, ?_⟩
      change Ty.all k b = Ty.all k (Code.realize .source a)
      exact congrArg (Ty.all k) ea

theorem represents (p : Policy) (h : Fits p d t) :
    ∃ a : Code (world p d), Canon p d a ∧ Conv t (a.realize .source) := by
  obtain ⟨n, hn, eq⟩ := h
  obtain ⟨a, ha, ea⟩ := shape_canon p hn
  exact ⟨a, ha, eq.trans (ea ▸ .refl)⟩

end FrontierResearch.Lowering.SourceForms
