import TLCA12.WalkCertReplay
import TLCA12.PatternCollect

/-! The result of checking a certificate specifies *all* admissible
orders for the associated finite graph. -/
namespace TLCA12.Offset.Pattern.WalkCert
variable {V X : Type} {g : Input V} {n : Nat} {xs : List V}

inductive Evidence (V : Type) where
  | zero (rows : V → Row)
  | one (rows : V → Row) (ops : List (Op V)) (first path last : Nat)
  | impossible (ops : List (Op V)) (final : Nat)

def Evidence.allows (e : Evidence V) (r : Nat) : Prop :=
  match e with
  | .zero _ => True
  | .one .. => 0 < r
  | .impossible .. => False

variable [DecidableEq V]

def zeroAt (t : Array (Fact V)) (i : Nat) : Bool :=
  match t[i]? with
  | none => false
  | some a => decide (a.strict = true ∧ a.x = a.y ∧ a.k = 0)

def opposite (t : Array (Fact V)) (i j k : Nat) : Bool :=
  match t[i]?, t[j]?, t[k]? with
  | some a,some b,some c =>
    decide (a.strict = true ∧ b.strict = true ∧ c.strict = true ∧
      a.y = a.x ∧ a.x = b.x ∧ b.y = c.x ∧ c.y = c.x ∧ ¬ (0 < a.k ↔ 0 < c.k))
  | _,_,_ => false

def check (g : Input V) (n : Nat) : Evidence V → Bool
  | .zero rows => localCheck g n true rows
  | .one rows ops i j k =>
    localCheck g n false rows && (replay g ops #[]).any (fun t => opposite t i j k)
  | .impossible ops i => (replay g ops #[]).any (fun t => zeroAt t i)

private theorem excludes {t : Array (Fact V)} {i} (h : Good g t) (e : zeroAt t i = true) :
    ¬ g.graph.Safe := by
  unfold zeroAt at e
  split at e
  · contradiction
  · rename_i a p
    obtain ⟨s,d,k⟩ := of_decide_eq_true e
    have f := h.get p
    simp only [Fact.holds,s,↓reduceIte,d,k] at f
    exact fun safe => safe _ f

private theorem excludes_zero {t : Array (Fact V)} {i j k} (h : Good g t)
    (e : opposite t i j k = true) : ¬ g.graph.Aligned := by
  unfold opposite at e
  split at e
  · rename_i a b c p q l
    obtain ⟨s,u,v,x,y,z,w,ne⟩ := of_decide_eq_true e
    have a' := h.get p
    have b' := h.get q
    have c' := h.get l
    simp only [Fact.holds,s,↓reduceIte,x] at a'
    simp only [Fact.holds,u,↓reduceIte,← y,z] at b'
    simp only [Fact.holds,v,↓reduceIte,w] at c'
    exact fun al => ne (al a' b' c')
  · contradiction

theorem sound (fin : ∀ v, v ∈ xs) {e : Evidence V} (ok : check g n e = true) (r : Nat) :
    g.graph.Solution r ↔ e.allows r := by
  rw [Graph.criterion fin]
  cases e with
  | zero rows =>
    have h := local_sound (g := g) (n := n) (align := true) (f := rows) ok
    exact ⟨fun _ => trivial,fun _ => ⟨h.safe,.inr h.aligned⟩⟩
  | one rows ops i j k =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    have h := local_sound (g := g) (n := n) (align := false) (f := rows) u
    cases t : replay g ops #[] with
    | none => rw [t] at v; contradiction
    | some a =>
      rw [t] at v
      have ne := excludes_zero (i := i) (j := j) (k := k)
        (replay_sound (by simp [Good]) t) v
      exact ⟨fun p => p.2.resolve_right ne,fun e => ⟨h.safe,.inl e⟩⟩
  | impossible ops i =>
    rw [check] at ok
    cases t : replay g ops #[] with
    | none => rw [t] at ok; contradiction
    | some a =>
      rw [t] at ok
      have ne := excludes (i := i) (replay_sound (by simp [Good]) t) ok
      exact ⟨fun p => ne p.1,False.elim⟩

theorem checked {m : Nat} {g : Input (Fin m)} {e : Evidence (Fin m)}
    (h : check g n e = true) (r : Nat) : g.graph.Solution r ↔ e.allows r :=
  sound (xs := List.finRange m) (fun v => List.mem_finRange v) h r

end TLCA12.Offset.Pattern.WalkCert
