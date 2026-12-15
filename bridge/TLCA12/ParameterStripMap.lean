import TLCA12.ParameterStrip

/-! Substitution and pointwise comparison through the two strip operations. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {X Y : Bundle}

theorem pair_eq {α β : Type} {x x' : α} {y y' : β}
    (e : x = x') (f : y = y') : (x,y) = (x',y') := by
  rw [e,f]

theorem finish_sub {e : X.Val V → Y.Val V} {f : X.Val W → Y.Val W}
    (s : KSub V W) (h : ∀ z, Y.sub (e z) s = f (X.sub z s))
    (n : Nat) (z : (strip X n).Val V) :
    (strip Y n).sub (finish e n z) s = finish f n ((strip X n).sub z s) := by
  induction n with
  | zero => exact h _
  | succ n ih => exact congrArg (fun y => (z.1.sub s,y)) (ih z.2)

theorem drop_sub {e : Ty V → X.Val V → Y.Val V} {f : Ty W → X.Val W → Y.Val W}
    (s : KSub V W) (h : ∀ a z, Y.sub (e a z) s = f (a.sub s) (X.sub z s))
    (n : Nat) (z : (strip X (n+1)).Val V) :
    (strip Y n).sub (drop e n z) s = drop f n ((strip X (n+1)).sub z s) := by
  induction n with
  | zero => exact h _ _
  | succ n ih => exact pair_eq (last_sub z.1 s) (ih z.2)

theorem finish_near {e : X.Val V → Y.Val V}
    (h : ∀ ⦃u v⦄, X.near u v → Y.near (e u) (e v))
    {z w : (strip X n).Val V} (l : (strip X n).near z w) :
    (strip Y n).near (finish e n z) (finish e n w) := by
  induction n with
  | zero => exact h l
  | succ n ih => exact ⟨l.1,ih l.2⟩

theorem drop_near {e : Ty V → X.Val V → Y.Val V}
    (h : ∀ ⦃a b : Ty V⦄ ⦃u v⦄, a.Conv b → X.near u v → Y.near (e a u) (e b v))
    {z w : (strip X (n+1)).Val V} (l : (strip X (n+1)).near z w) :
    (strip Y n).near (drop e n z) (drop e n w) := by
  induction n with
  | zero => exact h l.1 l.2
  | succ n ih => exact ⟨last_test l.1,ih l.2⟩

theorem peel_sub (d : Bool) (z : (Row (n+1)).Val V) (s : KSub V W) :
    (Row n).sub (peel d n z) s = peel d n ((Row (n+1)).sub z s) :=
  drop_sub (X := Ground) (Y := Ground) (e := fork d) (f := fork d) s
    (fun a u => fork_sub d a u s) n z

theorem peel_near (d : Bool) {z w : (Row (n+1)).Val V} (l : (Row (n+1)).near z w) :
    (Row n).near (peel d n z) (peel d n w) :=
  drop_near (X := Ground) (Y := Ground) (e := fork d)
    (fun ⦃_ _ _ _⦄ u v => fork_near d u v) l

end TLCA12.Offset.Pattern.Parameter.Motion
