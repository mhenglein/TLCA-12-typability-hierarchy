import TLCA12.Color

/-!
A single simultaneous first-order substitution recovers all labels.
The choice ignores both arguments of the free binary coordinate. The
markers do not consume any bound coordinates of a block.
-/
namespace TLCA12.Color
open FomegaCollapse Interface Target

variable {K : List Kind} {V W : World}

private theorem readBlock (k n : Nat) (t : Tree) (e : Target.Env V)
    (s : Sub V W) (p : Names W K) :
    read p ((bindBlock (eval k (t.act Dim.wk)) n e).sub s) =
      block n (read p ((eval k t (e.pre Dim.wk)).sub s)) := by
  induction n generalizing V W K with
  | zero => rw [bindBlock,eval_act,block]
  | succ n ih =>
    have push (A : Ty W) : read (p.up 2) (A.ren Ren.wk) =
        (read p A).ren KRen.wk := (read_ren p (p.up 2) Ren.wk KRen.wk (by intros; rfl) A).symm
    rw [bindBlock,Ty.sub,Target.read,ih,Target.Env.pre_push,← eval_ren,Ty.sub_wk,push,block,block_ren]

theorem readCoat (k : Nat) (t : Tree) (e : Target.Env V)
    (s : Sub V W) (p : Names W K) :
    read p ((eval k (coat t) e).sub s) = block k (read p ((eval k t e).sub s)) := by
  rw [coat,eval,readBlock,Env.pre_start]

inductive Label : World where
  | bottom : Label 0
  | tag (i : Nat) : Label 2

def labels : Target.Env Label := ⟨.bottom,fun i => .inr (.tag i)⟩

def Ground (K : List Kind) : World := fun n => KVar K (arity n)

def names (K : List Kind) : Names (Ground K) K := fun ⦃_⦄ x => x

def empty (V : World) : Ty V := .all 0 (.app .top Fin.elim0)

def restore (K : List Kind) : Sub Label (Ground K)
  | _, .bottom => empty _
  | _, .tag i =>
    match locate K i with
    | none => empty _
    | some x => .app (.old (n := 2) (m := 0) x) Fin.elim0

def decode (K : List Kind) (k : Nat) (t : Tree) : Con K .star :=
  read (names K) ((eval k t labels).sub (restore K))

theorem decode_atom (x : KVar K .star) (k : Nat) :
    decode K k (flag (index x)) = .var x := by
  simp only [decode,flag,eval,labels,Pick.build,Ty.sub,restore,lookup]
  rfl

theorem decode_coat (K : List Kind) (k : Nat) (t : Tree) :
    decode K k (coat t) = block k (decode K k t) := readCoat ..

/-- The outer block is absent. Each arrow child has k vacuous binders.
Names stay literal at all depths. -/
def Simple.target (k : Nat) : Simple K → Con K .star
  | .atom x => .var x
  | .arr a b => .arr (block k (a.target k)) (block k (b.target k))

theorem decode_tree (k : Nat) (s : Simple K) :
    decode K k s.paint = s.target k := by
  induction s with
  | atom x => exact decode_atom x k
  | arr a b ha hb =>
    change Con.arr (decode K k (coat a.paint)) (decode K k (coat b.paint)) = _
    rw [decode_coat,decode_coat,ha,hb,Simple.target]

theorem realize {Γ : List Tree} {t : Tm} {X : Tree} (ok : Good Γ t X) (K : List Kind) :
    ∃ b, ∀ k ≥ b, Ranked 1 (Γ.map (decode K k)) t (decode K k X) := by
  obtain ⟨b,h⟩ := ok
  refine ⟨b,fun k hk => ?_⟩
  have res := ((h k hk labels).has.sub (restore K)).toRanked (names K)
  simp only [display, List.map_map, Function.comp_def] at res
  exact res

end TLCA12.Color
