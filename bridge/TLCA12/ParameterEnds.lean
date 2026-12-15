import TLCA12.ParameterStripMap

/-! Beyond the exposed digits, keep the two readings of the same
list of proper types. The right reading duplicates its final cell. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def rest : Nat → Bundle
  | 0 => Ground
  | j+1 => .pair Ground (rest j)

def comb (d : Bool) : (j : Nat) → (rest j).Val V → Ty V
  | 0, x => if d then .arr x x else x
  | j+1, x => fork d x.1 (comb d j x.2)

theorem rest_nodes (j : Nat) : (rest j).nodes = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [rest,Bundle.nodes,ih];change 1+(j+1)=_;omega

theorem comb_sub (d : Bool) (j : Nat) (x : (rest j).Val V) (s : KSub V W) :
    (comb d j x).sub s = comb d j ((rest j).sub x s) := by
  induction j with
  | zero => cases d <;> rfl
  | succ j ih =>
    exact (fork_sub d x.1 (comb d j x.2) s).trans
      (congrArg (fork d (x.1.sub s)) (ih x.2))

theorem comb_near (d : Bool) {x y : (rest n).Val V} (l : (rest n).near x y) :
    (comb d n x).Conv (comb d n y) := by
  induction n with
  | zero =>
    cases d
    · exact l
    · exact .arr l l
  | succ n ih => exact fork_near d l.1 (ih l.2)

abbrev Live (a j : Nat) := strip (rest j) (a+1)

def delay (a j : Nat) (z : (Live (a+1) j).Val V) : (Live a (j+1)).Val V :=
  drop (X := rest j) (Y := rest (j+1)) (fun f y => (f,y)) (a+1) z

theorem delay_sub (z : (Live (a+1) n).Val V) (s : KSub V W) :
    (Live a (n+1)).sub (delay a n z) s = delay a n ((Live (a+1) n).sub z s) :=
  drop_sub s (fun _ _ => rfl) (a+1) z

theorem delay_near {z w : (Live (a+1) n).Val V} (l : (Live (a+1) n).near z w) :
    (Live a (n+1)).near (delay a n z) (delay a n w) :=
  drop_near (X := rest n) (Y := rest (n+1)) (e := fun f y => (f,y))
    (fun ⦃_ _ _ _⦄ u v => ⟨u,v⟩) l

end TLCA12.Offset.Pattern.Parameter.Motion
